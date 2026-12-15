import Dots.Upper.Limit
import Dots.Arithmetic.Omega

/-! Replies survive on the ledger and give a nonempty family without a least
point in native arithmetic. Only the last step needs an internal set of replies. -/
namespace Dots.Site
open ZFOA Filter

variable {L : Literal} {ι : Type}

def Received (a : Site L ι) (i : Nat) : Prop := i ∈ a.ledger.map Subtype.val

theorem Received.persist {a b : Site L ι} {i s d : Nat} (h : a.Received i)
    (m : Move s a b d) : b.Received i := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨p, m.ledger hp, rfl⟩

variable (G : (frame L ι).Generic sky)

theorem received_first : ∃ t, ∀ᶠ x in G.filter, x.a.Received (x.num t) := by
  apply G.pick_num (s := 0) (α := Empty) (β := Empty) (fun a _ _ i => a.Received i)
    (by rintro _ _ _ _ _ ⟨_, m, _⟩ _ h; exact h.persist m) Empty.elim Empty.elim
  filter_upwards [G.good 2] with x hx
  obtain ⟨p, b, m, he, _⟩ := first x.a (Nat.zero_lt_of_lt hx.1.1)
  refine ⟨b, m.obj, p.val, ⟨0, m.weaken (Nat.le_sub_one_of_lt hx.1.1), rfl⟩, ?_⟩
  simp [Received, he]

theorem received_domain {t : (frame L ι).Name}
    (ht : ∀ᶠ x in G.filter, x.a.Received (x.num t)) :
    L.δ.Eval ![G.native.num t] Empty.elim := by
  have h := G.native.los L.δ ![t]
  simp only [Matrix.comp_vecCons'', Matrix.empty_eq] at h
  apply h.mpr
  filter_upwards [ht] with x hx
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
  exact show L.domain (x.num t) from he ▸ p.property

theorem received_next {t : (frame L ι).Name}
    (ht : ∀ᶠ x in G.filter, x.a.Received (x.num t)) :
    ∃ u, (∀ᶠ x in G.filter, x.a.Received (x.num u)) ∧
      L.φ.Eval ![G.native.num u, G.native.num t] Empty.elim := by
  let R := fun (a : Site L ι) (_ : Empty → a.Obj) (ν : Unit → Nat) (i : Nat) =>
    a.Received i ∧ L.φ.Eval ![i, ν ()] Empty.elim
  have stable : ∀ ν i, (frame L ι).Stable 0 (fun a σ => R a σ ν i) := by
    rintro _ _ _ _ _ ⟨_, m, _⟩ _ ⟨hi, lt⟩
    exact ⟨hi.persist m, lt⟩
  have hp : ∀ᶠ x in G.filter, ∃ (b : Site L ι) (f : x.a.Obj → b.Obj) (i : Nat),
      (frame L ι).Move 1 f ∧ R b (f ∘ x.obj ∘ Empty.elim) (fun _ => x.num t) i := by
    filter_upwards [G.good 2, ht] with x hx hy
    obtain ⟨y, hmem, he⟩ := List.mem_map.mp hy
    obtain ⟨p, b, lt, m, hb, _⟩ := next x.a (Nat.zero_lt_of_lt hx.1.1) hmem
    refine ⟨b, m.obj, p.val, ⟨0, m.weaken (Nat.le_sub_one_of_lt hx.1.1), rfl⟩, ?_, ?_⟩
    · simp [Received, hb]
    · rw [← he]; exact lt
  obtain ⟨u, hu⟩ := G.pick_num R stable Empty.elim (fun _ => t) hp
  refine ⟨u, hu.mono fun _ h => h.1, ?_⟩
  have h := G.native.los L.φ ![u, t]
  simp only [Matrix.comp_vecCons'', Matrix.empty_eq] at h
  exact h.mpr (hu.mono fun _ hx => hx.2)

open FFL FirstOrder SetTheory

/-- If the model contains exactly the received values as a set, a ZF proof of
minimum would select a receipt, contradicting the next reply to that receipt. -/
theorem received_contradiction {V : Type*} [SetStructure V] [Nonempty V] [hV : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {c : G.native.M → V} (hc : graphs.Correct (ω : V) c) {S : V}
    (hS : ∀ z, z ∈ S ↔ ∃ t, (∀ᶠ x in G.filter, x.a.Received (x.num t)) ∧ c (G.native.num t) = z)
    (proof : 𝗭𝗙 ⊢ (translate L).minimum) : False := by
  have hm := ((translate L).models_minimum V).mp (Theory.Proof.sound proof hV)
  obtain ⟨t, ht⟩ := received_first G
  obtain ⟨z, hz, least⟩ := hm ω ((eval_numberDomain _).mpr rfl) S (by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := (hS y).mp hy
    exact ⟨hc.into _, (hc.eval_domain L _).mpr (received_domain G hv)⟩)
    ⟨_, (hS _).mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨v, hv, rfl⟩ := (hS z).mp hz
  obtain ⟨u, hu, lt⟩ := received_next G hv
  exact least _ ((hS _).mpr ⟨u, hu, rfl⟩) ((hc.eval_lt L _ _).mpr lt)

end Dots.Site
