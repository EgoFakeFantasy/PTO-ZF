import Dots.Lower.Rest

namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

/-- Only arithmetic facts, including the one needed when a key is
immediately followed by its black collecting neighbour. -/
structure Layout (n : Nat) : Prop where
  natural : ∀ a ∈ D.pages, a ∈ (ω : V)
  width : ∀ a ∈ D.pages, D.width a ∈ (ω : V)
  limit : ∀ a ∈ D.pages, D.q a ≤ n
  lt : ∀ a ∈ D.pages, ∀ b ∈ D.pages, D.ctrl a ∈ D.ctrl b ↔ D.q a < D.q b
  idx : ∀ a ∈ D.pages, ∀ i, D.Surface a i → D.idx a i = i
  bridge : ∀ a ∈ D.pages, ∀ i ∈ D.width a, D.bridge a i → succ i ∈ D.width a
  add : ∀ i ∈ (ω : V), D.add 0 i = i

variable {D} {n k : Nat} {a α i p β h : V}

theorem Layout.slot (L : D.Layout n) (ha : a ∈ D.pages) (hi : i ∈ D.width a) : i ∈ (ω : V) :=
  IsTransitive.ω.mem_trans hi (L.width a ha)

theorem Correct.ready (ok : D.Correct n a α) (L : D.Layout n) (le : k ≤ n) :
    D.Ready (D.Rest k) a α := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro i hi z hz
  obtain ⟨vis,hid⟩ := ok.2.2 i hi
  by_cases surf : D.off a i = 0
  · have eq := vis surf
    obtain ⟨β,w,bridge⟩ : ∃ β, D.Witness n i α z β ∧
        (D.bridge a i → range β ⊆ dom (α ‘ (succ i))) := by
      by_cases br : D.bridge a i
      · obtain ⟨β,w,b⟩ := eq.2 br z hz
        exact ⟨β,w,fun _ => b⟩
      · obtain ⟨β,w⟩ := ((eq.1 z).mp hz).2
        exact ⟨β,w,fun b => (br b).elim⟩
    obtain ⟨p,f,e,head,val,pre,mask,r⟩ := w
    refine ⟨p,β,?_,r.restrict fun _ _ lt _ drop => ⟨lt.trans_le le,drop⟩⟩
    rw [Matches, L.idx a ok.1.1 i ⟨hi,surf⟩, surf]
    refine ⟨val,head,?_,⟨f,e,mask⟩,bridge⟩
    intro x hx
    rw [L.add x (IsTransitive.ω.mem_trans hx (L.slot ok.1.1 hi))]
    exact pre x hx
  · obtain ⟨p,β,m,r⟩ := hid surf z hz
    exact ⟨p,β,m,r.restrict fun _ _ lt h _ => ⟨lt.trans_le le,h⟩⟩

theorem Correct.localTokens (ok : D.Correct n p β) (L : D.Layout n)
    (rest : D.Rest n (D.ctrl p) p β) : D.Local p β := by
  intro j hj
  have defn : ℒₛₑₜ-predicate (fun i => D.down p i j) := by definability
  obtain ⟨f,hf,_⟩ := Mask.existsUnique _ defn β
  refine ⟨f,hf,((ok.2.2 j hj.1).1 hj.2 |>.1 _).mpr ⟨?_,β,p,f,rfl,hj,ok.1,fun _ _ => rfl,hf,rest⟩⟩
  apply kpair_mem_iff.mpr
  refine ⟨L.natural p ok.1.1, hf.mem_tuples (by rw [ok.1.2.1.2]; exact L.width p ok.1.1)
    (ok.1.2.2.1 j hj.1).1.zero_mem ?_⟩
  exact fun i _ d => ok.1.2.2.2.2 i j d

end Dots.Table
