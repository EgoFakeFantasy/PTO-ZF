import Dots.Lower.Definable
import Dots.Lower.Layout

/-! A birth freezes the tokens using only the preceding values. At a black
birth Collection supplies a common bound for the new bridge, if needed. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {D : Table V} {n : Nat} {a b i j α γ z β : V}

theorem Witness.transfer (w : D.Witness n i α z β) (pre : Prefix i α γ) :
    D.Witness n i γ z β := by
  obtain ⟨p,f,e,s,v,h,m,r⟩ := w
  exact ⟨p,f,e,s,v,fun x hx => (h x hx).trans (pre x hx),m,r⟩

theorem witness_congr (pre : Prefix i α γ) : D.Witness n i α z β ↔ D.Witness n i γ z β :=
  ⟨fun w => w.transfer pre, fun w => w.transfer fun x hx => (pre x hx).symm⟩

private theorem Equation.with_cover (e : D.Equation n a α i) (pre : Prefix i α γ)
    (same : α ‘ i = γ ‘ i) (cover : D.bridge b i → ∀ z ∈ tokens (α ‘ i),
      ∃ β, D.Witness n i α z β ∧ range β ⊆ dom (γ ‘ (succ i))) : D.Equation n b γ i := by
  unfold Equation
  simp only [← same, ← witness_congr pre]
  exact ⟨e.1,cover⟩

theorem Equation.transfer (e : D.Equation n a α i) (pre : Prefix i α γ)
    (same : α ‘ i = γ ‘ i) (bridge : D.bridge b i → D.bridge a i)
    (next : D.bridge b i → α ‘ (succ i) = γ ‘ (succ i)) : D.Equation n b γ i := by
  apply e.with_cover pre same
  intro br
  rw [← next br]
  exact e.2 (bridge br)

variable (D) in
noncomputable def point (n : Nat) (j α U : V) : V :=
  ⟨U, {z ∈ Circle.I U ; ∃ β, D.Witness n j α z β}⟩ₖ

variable (D) in
@[simp] theorem point_dom (n : Nat) (j α U : V) : dom (D.point n j α U) = U :=
  dom_pair _ _

variable (D) in
theorem point_equation (n : Nat) (hf : Assigned j α) (U : V) (no : ¬D.bridge b j) :
    D.Equation n b (Assigned.extend α (D.point n j α U)) j := by
  obtain ⟨_,old,last⟩ := hf.extend_spec (D.point n j α U)
  refine ⟨fun z => ?_,fun br => (no br).elim⟩
  rw [last]
  simp only [witness_congr old]
  rw [point, dom_pair, tokens_pair, mem_sep_iff]

variable (D) in
theorem point_white (n : Nat) (j α X : V) :
    Ok (D.point n j α (whiteDom X)) ∧ Below X (D.point n j α (whiteDom X)) ∧
      ∀ y, Dark y → Below X y → Below (D.point n j α (whiteDom X)) y :=
  Value.white X _ sep_subset

variable (D) in
theorem point_black (n : Nat) (j α : V) :
    ∃ U, Ok (D.point n j α U) ∧ Dark (D.point n j α U) ∧ range α ⊆ U := by
  obtain ⟨U,sub,h⟩ := Value.black (range α)
  exact ⟨U,(h _).1,(h _).2,sub⟩

/-- Collect ranges, not a choice function. The old equation alone guarantees
that the relation is total on the token set. -/
theorem Equation.collect (e : D.Equation n a α i) :
    ∃ T, ∀ z ∈ tokens (α ‘ i), ∃ β, D.Witness n i α z β ∧ range β ⊆ T := by
  obtain ⟨t,ht⟩ := collection (tokens (α ‘ i))
    (fun z A => ∃ β, D.Witness n i α z β ∧ A = range β) (by definability) (by
      intro z hz
      obtain ⟨β,w⟩ := ((e.1 z).mp hz).2
      exact ⟨range β,β,w,rfl⟩)
  refine ⟨⋃ˢ t,fun z hz => ?_⟩
  obtain ⟨_,mem,β,w,rfl⟩ := ht z hz
  exact ⟨β,w,subset_sUnion_of_mem mem⟩

/-- The new black domain covers both the old values and a full witness
range per token of its predecessor, independently of the new page. -/
theorem Equation.black (e : D.Equation n a α i) (hf : Assigned j α) (hs : succ i = j) :
    ∃ U, Ok (D.point n j α U) ∧ Dark (D.point n j α U) ∧ range α ⊆ U ∧
      ∀ b, D.Equation n b (Assigned.extend α (D.point n j α U)) i := by
  subst j
  obtain ⟨T,cover⟩ := e.collect
  obtain ⟨U,sub,h⟩ := Value.black (range α ∪ T)
  refine ⟨U,(h _).1,(h _).2,fun _ hx => sub _ (mem_union_iff.mpr (.inl hx)),fun b => ?_⟩
  obtain ⟨_,old,last⟩ := hf.extend_spec (D.point n (succ i) α U)
  refine e.with_cover (fun x hx => (old x (mem_succ_iff.mpr (.inr hx))).symm)
    (old i (mem_succ_self i)).symm ?_
  intro _ z hz
  rw [last,point_dom]
  obtain ⟨β,w,bound⟩ := cover z hz
  exact ⟨β,w,fun x hx => sub _ (mem_union_iff.mpr (.inr (bound x hx)))⟩

end Dots.Table
