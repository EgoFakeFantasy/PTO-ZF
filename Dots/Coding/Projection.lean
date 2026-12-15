import Dots.Coding.Levels
import Dots.Coding.Reach
import Dots.Coding.HistoryMap

/-! A legal history projects to its last state. The domain includes private
intermediate states, but an edge always consumes one public command. -/
namespace Dots
open FFL FirstOrder ZFOA ZFOA.History

structure K (n : Nat) where
  node : Semisentence ℒₒᵣ 1
  edge : Semisentence ℒₒᵣ 2
  node_spec : ∀ x : Nat, node.Eval ![x] Empty.elim ↔ ReachCode n x
  edge_spec : ∀ y x : Nat, edge.Eval ![y,x] Empty.elim ↔
    ∃ b a : State, Encodable.encode b = y ∧ Encodable.encode a = x ∧ Step n b a

namespace K

def root (n : Nat) : Nat := Encodable.encode (seed n)

private def parent (x : Nat) : State := (Encodable.decode x).getD (seed 0)

/-- Re-encoding the input prevents a failed decode from witnessing an edge. -/
private def check (n y x c : Nat) : Prop :=
  Encodable.encode (parent x) = x ∧ (step n (parent x) c).map Encodable.encode = some y

open Primrec in
private theorem check_primrec (n : Nat) :
    PrimrecPred fun p : (Nat × Nat) × Nat => check n p.1.1 p.1.2 p.2 := by
  have read : Primrec parent := option_getD.comp Primrec.decode (const (seed 0))
  have a : Primrec fun p : (Nat × Nat) × Nat => parent p.1.2 := read.comp (snd.comp fst)
  have run := step_primrec.comp ((const n).pair (a.pair snd))
  exact (Primrec.eq.comp (Primrec.encode.comp a) (snd.comp fst)).and
    (Primrec.eq.comp ((option_map₁ Primrec.encode).comp run) (option_some.comp (fst.comp fst)))

private theorem edge_re (n : Nat) : REPred fun p : Nat × Nat => ∃ c, check n p.1 p.2 c := by
  classical
  have h : Partrec (fun p : Nat × Nat => Nat.rfind fun c => Part.some (decide (check n p.1 p.2 c))) :=
    Partrec.rfind (check_primrec n).computablePred.decide.partrec
  refine h.dom_re.of_eq fun p => Nat.rfind_dom.trans ?_
  simp

theorem nonempty (n : Nat) : Nonempty (K n) := by
  obtain ⟨φ,hφ⟩ := ReachCode.arithmetic
  obtain ⟨ψ,hψ⟩ := exists_binary_semisentence (edge_re n)
  refine ⟨⟨φ ⇜ ![↑n,#0],ψ,fun x => ?_,fun y x => (hψ y x).trans ?_⟩⟩
  · simpa [Semiformula.eval_substs] using hφ n x
  · constructor
    · rintro ⟨c,hx,h⟩
      obtain ⟨b,hb,hy⟩ := Option.map_eq_some_iff.mp h
      exact ⟨b,parent x,hy,hx,c,hb⟩
    · rintro ⟨b,a,rfl,rfl,c,hc⟩
      exact ⟨c,by simp [check, parent, hc]⟩

noncomputable def get (n : Nat) : K n := Classical.choice (nonempty n)

/-- The arbitrary default for rejected histories is never used on the tree. -/
def project (n x : Nat) : Nat :=
  ((machine.eval n (ConeCode.decode x)).map Encodable.encode).getD 0

open Primrec in
theorem project_primrec (n : Nat) : Primrec (project n) := by
  have run := (machine.eval_primrec seed_primrec step_primrec).comp
    ((const n).pair ConeCode.decode_primrec)
  exact option_getD.comp ((option_map₁ Primrec.encode).comp run) (const 0)

theorem project_zero (n : Nat) : project n 0 = root n := by
  rw [← ConeCode.root_eq_zero]
  simp [project, ConeCode.root, ConeCode.decode, machine, root]

variable {n : Nat} (k : K n)

theorem edge_encode (b a : State) :
    k.edge.Eval ![Encodable.encode b,Encodable.encode a] Empty.elim ↔ Step n b a := by
  simp [k.edge_spec, Encodable.encode_inj]

theorem maps (δ : Semisentence ℒₒᵣ 1) (S : Semisentence ℒₒᵣ 2)
    (legal : ∀ x : Nat, δ.Eval ![x] Empty.elim ↔ tree.legal n (ConeCode.decode x))
    (edge : ∀ y x : Nat, S.Eval ![y,x] Empty.elim ↔ ConeCode.step y x) :
    HistoryMap.Maps δ k.node S k.edge (project n) := by
  constructor
  · intro x hx
    obtain ⟨a,ha⟩ := (legal x).mp hx
    exact (k.node_spec _).mpr ⟨a,eval_reach ha,by simp [project,ha]⟩
  · intro y x hy _ e
    obtain ⟨b,hb⟩ := (legal y).mp hy
    obtain ⟨c,hc⟩ := (edge y x).mp e
    obtain ⟨a,ha,hstep⟩ := machine.eval_snoc_iff.mp (hc ▸ hb)
    simp only [project,hb,ha,Option.map_some,Option.getD_some]
    exact (k.edge_encode b a).mpr ⟨c,hstep⟩

open SetTheory ArithmeticPullback

/-- Internal accessibility at the numeral for the seed, not an assertion
about arbitrary external paths or a standardness hypothesis on omega. -/
def SeedSafe : Prop :=
  ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [ORingStructure {x : V // x ∈ (ω : V)}],
    graphs.Correct (ω : V) (fun x : {x : V // x ∈ (ω : V)} => x.val) →
    ElemArithmetic {x : V // x ∈ (ω : V)} →
    ((↑(root n) : ClosedSemiterm ℒₒᵣ 0).val ![] Empty.elim : {x : V // x ∈ (ω : V)}).val ∈
      InternalAcc.acc (domain (ω : V) k.node) (two_definable ω k.edge)

theorem rootSafe (safe : k.SeedSafe) : RootSafe tree n := by
  intro δ S legal edge V _ _ _ _ hc elem
  change ElemArithmetic {x : V // x ∈ (ω : V)} at elem
  have init : δ.Eval ![(0 : Nat)] Empty.elim := by
    apply (legal 0).mpr
    rw [← ConeCode.root_eq_zero, ConeCode.root, ConeCode.decode, Denumerable.ofNat_encode]
    exact machine.empty n
  refine HistoryMap.pullback (project_primrec n).to_comp hc elem (k.maps δ S legal edge) init ?_
  rw [HistoryMap.lift_zero, project_zero]
  exact safe V hc elem

end K
end Dots
