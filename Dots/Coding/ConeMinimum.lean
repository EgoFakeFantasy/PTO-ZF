import Dots.Coding.ConeTransfer
import Dots.Arithmetic.ArithmeticPullback
import Dots.Arithmetic.Omega
import Dots.SetTheory.InternalKB

/-! The local cone decomposition laws transfer by arithmetic elementarity.
Root accessibility supplies the set-theoretic induction. -/
namespace ZFOA.History.ConeSyntax
open FFL FirstOrder SetTheory ArithmeticPullback

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [ORingStructure {x : V // x ∈ (ω : V)}] {C : ConeSyntax} {L : Literal}
local notation "M" => {x : V // x ∈ (ω : V)}

theorem decompose (hc : graphs.Correct (ω : V) (fun x : M => x.val)) (h : C.Holds L M) :
    InternalKB.Decomposition (domain (ω : V) L.δ) 0 (two ω C.step) (two ω C.ext)
      (two ω L.φ) (three ω C.key) := by
  have pack (x : M) : x.val ∈ domain (ω : V) L.δ ↔ L.δ.Eval ![x] Empty.elim := by
    rw [mem_domain, one_eval hc L.δ x, and_iff_right x.property]
  let num (x : V) (hx : x ∈ domain (ω : V) L.δ) : M := ⟨x, (mem_domain.mp hx).1⟩
  have inA (x : V) (hx : x ∈ domain (ω : V) L.δ) := (pack (num x hx)).mp hx
  constructor
  · intro x hx
    rcases h.rooted (num x hx) (inA x hx) with e | e
    · exact .inl ((congrArg Subtype.val e).trans hc.val_zero)
    · exact .inr (hc.val_zero ▸ (two_eval hc C.ext (num x hx) 0).mpr e)
  · intro p _; infer_instance
  · intro p hp x hx e
    obtain ⟨i, hi⟩ := h.cover _ (inA p hp) _ (inA x hx)
      ((two_eval hc C.ext (num x hx) (num p hp)).mp e)
    exact ⟨i.val, i.property, (three_eval hc C.key (num p hp) (num x hx) i).mpr hi⟩
  · rintro p hp i hi ⟨x,hx,k⟩
    let j : M := ⟨i, hi⟩
    obtain ⟨c, hA, step, below⟩ := h.fiber _ (inA p hp) j
      ⟨_, inA x hx, (three_eval hc C.key (num p hp) (num x hx) j).mp k⟩
    refine ⟨c.val, (pack c).mpr hA, (two_eval hc C.step c (num p hp)).mpr step, ?_⟩
    intro y hy key
    rcases below _ (inA y hy) ((three_eval hc C.key (num p hp) (num y hy) j).mp key) with e | e
    · exact .inl (congrArg Subtype.val e)
    · exact .inr ((two_eval hc C.ext (num y hy) c).mpr e)
  · intro p hp x hx e lt
    apply h.last _ (inA p hp) _ (inA x hx) _ ((two_eval hc L.φ (num p hp) (num x hx)).mp lt)
    exact Or.imp Subtype.ext ((two_eval hc C.ext (num x hx) (num p hp)).mp) e
  · intro p hp x hx y hy i hi j hj k l ij lt
    exact h.siblings _ (inA p hp) _ (inA x hx) _ (inA y hy) ⟨i,hi⟩ ⟨j,hj⟩
      ((three_eval hc C.key (num p hp) (num x hx) ⟨i,hi⟩).mp k)
      ((three_eval hc C.key (num p hp) (num y hy) ⟨j,hj⟩).mp l)
      ((hc.lt _ _).mp ij) ((two_eval hc L.φ (num y hy) (num x hx)).mp lt)

/-- No order comparison occurs in this obligation. -/
def Accessible (step : Semisentence ℒₒᵣ 2) (δ : Semisentence ℒₒᵣ 1) : Prop :=
  ∀ (U : Type) [SetStructure U] [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ [ORingStructure {x : U // x ∈ (ω : U)}],
      graphs.Correct (ω : U) (fun x : {x : U // x ∈ (ω : U)} => x.val) →
      (∀ σ : Sentence ℒₒᵣ, Nat↓[ℒₒᵣ] ⊧ σ → {x : U // x ∈ (ω : U)}↓[ℒₒᵣ] ⊧ σ) →
      (0 : U) ∈ InternalAcc.acc (domain (ω : U) δ) (two_definable ω step)

theorem minimum (h : C.Holds L Nat) (safe : Accessible C.step L.δ) : TrueArithmeticMinimum L := by
  apply TrueArithmeticMinimum.omega_iff.mpr
  intro U _ _ _ _ hc elem S sub ne dom
  have D := decompose hc (C.transfer L h elem)
  have bound : S ⊆ domain (ω : U) L.δ := fun x hx => mem_domain.mpr
    ⟨sub x hx, (one_eval hc L.δ ⟨x, sub x hx⟩).mpr (dom _ hx)⟩
  obtain ⟨x, hx, least⟩ := InternalKB.minimum_of_acc D (two_definable ω C.ext)
    (two_definable ω L.φ) (safe U hc elem) S bound ne
  exact ⟨⟨x,sub x hx⟩, hx, fun y hy lt => least _ hy ((two_eval hc L.φ y ⟨x,sub x hx⟩).mpr lt)⟩

end ZFOA.History.ConeSyntax
