import Dots.Game.Origin
import Dots.Coding.Recursive
import Dots.Arithmetic.Represent

/-! Private replay exposes the intermediate states of a public write. In
particular, the state just before each birth is itself a valid table key. -/
namespace Dots

inductive Reach : Nat → State → Prop where
  | seed (n : Nat) : Reach n (Dots.seed n)
  | clip {n q : Nat} {a : State} (ha : Reach n a) (hq : q ≤ n) :
      Reach n (a.control q a.now.pin)
  | push {n : Nat} {a : State} {x : Option Nat} (ha : Reach n a)
      (hx : (x.all fun i => decide (i < a.now.width)) = true) : Reach n (a.push n x)
  | descend {n i : Nat} {a b : State} (ha : Reach n a) (hd : a.descend n i = some b) :
      Reach n b
  | fold {n i t : Nat} {a b : State} (ha : Reach n a) (hf : a.fold i t = some b) :
      Reach n b

variable {n i t k : Nat} {a b : State} {x : Option Nat} {r : Page} {z : Dot}

theorem Reach.origin (ha : Reach n a) : a.Origin n := by
  induction ha with
  | seed => exact seed_origin n
  | clip _ hq ih => exact ih.control hq ih.shape.now.pin
  | push _ _ ih => exact ih.push _
  | descend _ h ih => exact ih.descend h
  | fold _ h ih => exact ih.fold h

theorem Reach.shape (ha : Reach n a) : a.Shape n := ha.origin.shape

theorem Reach.batch (ha : Reach n a)
    (hx : (x.all fun i => decide (i < a.now.width)) = true) (k : Nat) :
    Reach n (a.batch n x k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [State.batch]
    apply ih.push
    cases k with
    | zero => exact hx
    | succ k =>
      cases x <;> simp [State.batch, State.push, Page.width]

theorem Reach.write (ha : Reach n a) (hw : a.write n x k = some b) : Reach n b := by
  obtain ⟨_,hx,rfl⟩ := State.write_spec hw
  exact (ha.clip ((Nat.sub_le _ 1).trans ha.shape.now.q)).batch hx (k+1)

theorem Reach.step (ha : Reach n a) (h : Step n b a) : Reach n b := by
  rcases h.cases with ⟨_,hd⟩ | ⟨_,_,hw⟩ | ⟨_,_,hf⟩
  · exact ha.descend hd
  · exact ha.write hw
  · exact ha.fold hf

theorem eval_reach {xs : List Nat} (h : machine.eval n xs = some a) : Reach n a := by
  induction xs using List.reverseRecOn generalizing a with
  | nil => cases Option.some.inj h; exact Reach.seed n
  | append_singleton xs c ih =>
    obtain ⟨b,hb,hc⟩ := machine.eval_snoc_iff.mp h
    exact (ih hb).step ⟨c,hc⟩

/-- A fold can change the whole current page, but never the immutable ledger.
At a push the last entry recovers exactly the pre-push state. -/
theorem Reach.saved (ha : Reach n a) (hr : a.past[t]? = some r) :
    Reach n ⟨a.past.take t, r⟩ := by
  induction ha with
  | seed => simp [Dots.seed] at hr
  | clip _ _ ih => exact ih hr
  | descend _ hd ih =>
    obtain ⟨_,_,rfl⟩ := State.descend_spec hd
    exact ih hr
  | fold _ hf ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := State.fold_spec hf
    exact ih hr
  | @push a x ha _ ih =>
    dsimp only [State.push] at hr ⊢
    have ht : t ≤ a.past.length := by
      simpa [Nat.lt_succ_iff] using (List.getElem?_eq_some_iff.mp hr).choose
    rw [List.take_append_of_le_length ht]
    rcases ht.eq_or_lt with rfl | lt
    · simp at hr
      simp [← hr, ha]
    · rw [List.getElem?_append_left lt] at hr
      exact ih hr

theorem Reach.tick (ha : Reach n a) (hz : a.now.dots[i]? = some z) :
    ∃ r, a.past[z.tick]? = some r ∧ Reach n ⟨a.past.take z.tick, r⟩ := by
  obtain ⟨_,r,hr,_⟩ := ha.shape.now.dot hz
  exact ⟨r,hr,ha.saved hr⟩

def ReachCode (n c : Nat) : Prop := ∃ a, Reach n a ∧ Encodable.encode a = c

theorem reachCode_encode : ReachCode n (Encodable.encode a) ↔ Reach n a := by
  simp [ReachCode, Encodable.encode_inj]

namespace ReachCode

private abbrev Cmd := Nat × Nat × Nat

/-- Tags 0,1,2,3 and higher stand for clip, black birth, white birth,
descent and fold respectively. No public multi-birth shortcuts are needed. -/
private def act (n : Nat) (a : State) (u : Cmd) : Option State :=
  if u.1 = 0 then
    if u.2.1 ≤ n then some (a.control u.2.1 a.now.pin) else none
  else if u.1 = 1 then some (a.push n none)
  else if u.1 = 2 then
    if u.2.1 < a.now.width then some (a.push n (some u.2.1)) else none
  else if u.1 = 3 then a.descend n u.2.1
  else a.fold u.2.1 u.2.2

private def replay : ZFOA.Replay State :=
  ⟨seed,fun n a c => act n a (Denumerable.ofNat Cmd c)⟩

private theorem extend {xs : List Nat} (ha : replay.eval n xs = some a)
    (u : Cmd) (h : act n a u = some b) : ∃ ys, replay.eval n ys = some b := by
  refine ⟨xs ++ [Encodable.encode u], replay.eval_snoc_iff.mpr ⟨a,ha,?_⟩⟩
  simp only [replay, Denumerable.ofNat_encode, h]

private theorem complete (ha : Reach n a) : ∃ xs, replay.eval n xs = some a := by
  induction ha with
  | seed => exact ⟨[],rfl⟩
  | @clip q a _ hq ih =>
    obtain ⟨xs,h⟩ := ih
    exact extend h (0,q,0) (by simp [act, hq])
  | @push a x _ hx ih =>
    obtain ⟨xs,h⟩ := ih
    cases x with
    | none => exact extend h (1,0,0) rfl
    | some j =>
      simp at hx
      exact extend h (2,j,0) (by simp [act, hx])
  | @descend i a b _ hd ih =>
    obtain ⟨xs,h⟩ := ih
    exact extend h (3,i,0) hd
  | @fold i t a b _ hf ih =>
    obtain ⟨xs,h⟩ := ih
    exact extend h (4,i,t) hf

private theorem sound {xs : List Nat} (h : replay.eval n xs = some b) : Reach n b := by
  induction xs using List.reverseRecOn generalizing b with
  | nil => cases Option.some.inj h; exact Reach.seed n
  | append_singleton xs c ih =>
    obtain ⟨a,ha,hc⟩ := replay.eval_snoc_iff.mp h
    have r := ih ha
    change act n a (Denumerable.ofNat Cmd c) = some b at hc
    unfold act at hc
    split at hc
    · split at hc
      · cases Option.some.inj hc; exact r.clip (by assumption)
      · contradiction
    split at hc
    · cases Option.some.inj hc; exact r.push rfl
    split at hc
    · split at hc
      · cases Option.some.inj hc
        exact r.push (decide_eq_true (by assumption))
      · contradiction
    split at hc
    · exact r.descend hc
    · exact r.fold hc

open Primrec

private theorem act_primrec : Primrec fun p : Nat × State × Cmd => act p.1 p.2.1 p.2.2 := by
  have a : Primrec fun p : Nat × State × Cmd => p.2.1 := fst.comp snd
  have u : Primrec fun p : Nat × State × Cmd => p.2.2 := snd.comp snd
  have tag := fst.comp u
  have i := fst.comp (snd.comp u)
  have page := State.now_primrec.comp a
  have control := State.control_primrec.comp (a.pair (i.pair (Page.pin_primrec.comp page)))
  have black := State.push_primrec.comp (a.pair (fst.pair (const none)))
  have white := State.push_primrec.comp (a.pair (fst.pair (option_some.comp i)))
  exact Primrec.ite (Primrec.eq.comp tag (const 0))
    (Primrec.ite (nat_le.comp i fst) (option_some.comp control) (const none)) <|
    Primrec.ite (Primrec.eq.comp tag (const 1)) (option_some.comp black) <|
    Primrec.ite (Primrec.eq.comp tag (const 2))
      (Primrec.ite (nat_lt.comp i (Page.width_primrec.comp page)) (option_some.comp white)
        (const none)) <|
    Primrec.ite (Primrec.eq.comp tag (const 3))
      (State.descend_primrec.comp (a.pair (fst.pair i)))
      (State.fold_primrec.comp (a.pair (snd.comp u)))

/-- Numeric certificate checker. In particular an aborted replay cannot
certify even code zero. -/
def Check (n c w : Nat) : Prop :=
  (replay.eval n (Denumerable.ofNat (List Nat) w)).map Encodable.encode = some c

theorem check_primrec : PrimrecPred fun p : (Nat × Nat) × Nat => Check p.1.1 p.1.2 p.2 := by
  have ev := replay.eval_primrec seed_primrec (act_primrec.comp
    (fst.pair ((fst.comp snd).pair ((Primrec.ofNat Cmd).comp (snd.comp snd)))))
  exact Primrec.eq.comp ((option_map₁ Primrec.encode).comp (ev.comp
    ((fst.comp fst).pair ((Primrec.ofNat (List Nat)).comp snd)))) (option_some.comp (snd.comp fst))

theorem iff_check {c : Nat} : ReachCode n c ↔ ∃ w, Check n c w := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨xs,h⟩ := complete ha
    exact ⟨Encodable.encode xs,by simp [Check,h]⟩
  · rintro ⟨w,h⟩
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a,sound ha,he⟩

theorem re : REPred fun p : Nat × Nat => ReachCode p.1 p.2 := by
  classical
  have h : Partrec (fun p : Nat × Nat => Nat.rfind fun w => Part.some (decide (Check p.1 p.2 w))) :=
    Partrec.rfind check_primrec.computablePred.decide.partrec
  refine h.dom_re.of_eq fun p => ?_
  refine Nat.rfind_dom.trans ?_
  simp [iff_check]

open FFL FirstOrder in
theorem arithmetic : ∃ φ : Semisentence ℒₒᵣ 2,
    ∀ n c : Nat, φ.Eval ![n,c] Empty.elim ↔ ReachCode n c :=
  ZFOA.exists_binary_semisentence re

end ReachCode
end Dots
