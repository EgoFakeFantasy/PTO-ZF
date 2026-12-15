import Dots.Lower.Restore

/-! Only one old equation can acquire a bridge. Decide whether that happened
before choosing the domain of the new black dot. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

structure Append (a b : V) : Prop where
  copy : D.Copy a b id
  width : D.width b = succ (D.width a)
  tick : D.tick b (D.width a) = a
  off : D.off b (D.width a) = 0
  last : ¬ D.bridge b (D.width a)
  old : ∀ i ∈ D.width a, D.off b i = D.off a i ∧ D.bound b i = D.bound a i
  next : ∀ i ∈ D.width a, D.bridge b i → D.bridge a i ∨
    (D.off a i = 0 ∧ succ i = D.width a ∧ D.dark b (D.width a))
  q : D.q b = D.q a
  pin : ∀ i, D.pin b i ↔ D.pin a i
  dark : D.dark b (D.width a) → ∀ α v, D.Val a α → Ok v → Dark v → range α ⊆ dom v →
    D.Val b (Assigned.extend α v)
  white : ¬ D.dark b (D.width a) → ∃ x ∈ D.width a, ∀ α v, D.Val a α → Ok v → Below (α ‘ x) v →
    (∀ j ∈ D.width a, D.dark a j → D.down a x j → Below v (α ‘ j)) → D.Val b (Assigned.extend α v)

variable {D} {a b α : V} {n : Nat}

private theorem Append.choose (e : D.Append a b) (ok : D.Correct n a α) :
    ∃ U, let η := Assigned.extend α (D.point n (D.width a) α U)
         D.Val b η ∧ ∀ i ∈ D.width a, D.off a i = 0 → succ i = D.width a →
           D.dark b (D.width a) → D.Equation n b η i := by
  by_cases black : D.dark b (D.width a)
  · by_cases prev : ∃ i ∈ D.width a, D.off a i = 0 ∧ succ i = D.width a
    · obtain ⟨i,hi,root,last⟩ := prev
      obtain ⟨U,h,d,sub,cover⟩ := ((ok.2.2 i hi).1 root).black ok.1.2.1 last
      refine ⟨U,e.dark black _ _ ok.1 h d (by rwa [point_dom]),?_⟩
      intro j _ _ hj _
      have eq : j = i := SetTheory.succ_inj.mp (hj.trans last.symm)
      subst j
      exact cover b
    · obtain ⟨U,h,d,sub⟩ := D.point_black n (D.width a) α
      exact ⟨U,e.dark black _ _ ok.1 h d (by rwa [point_dom]),
        fun i hi root last _ => (prev ⟨i,hi,root,last⟩).elim⟩
  · obtain ⟨x,hx,put⟩ := e.white black
    obtain ⟨h,low,high⟩ := D.point_white n (D.width a) α (α ‘ x)
    exact ⟨whiteDom (α ‘ x),put _ _ ok.1 h low (fun j hj dark lt =>
      high _ ((ok.1.2.2.1 j hj).2 dark) (ok.1.2.2.2.2 x j lt)),fun _ _ _ _ d => (black d).elim⟩

theorem Append.extend (e : D.Append a b) (L : D.Layout n) (ok : D.Correct n a α)
    (localTokens : D.Local a α) : ∃ η, D.Correct n b η ∧ Prefix (D.width a) α η := by
  obtain ⟨U,val,cover⟩ := e.choose ok
  let η := Assigned.extend α (D.point n (D.width a) α U)
  have keep : Prefix (D.width a) α η := fun i hi =>
    ((ok.1.2.1.extend_spec _).2.1 i hi).symm
  refine ⟨η,⟨val,?_,?_⟩,keep⟩
  · intro t ht
    rw [e.width,mem_succ_iff] at ht
    rcases ht with rfl|ht
    · intro p he j hj
      rw [e.tick] at he
      subst p
      obtain ⟨f,mask,token⟩ := localTokens j hj
      rw [e.off,L.add j (L.slot ok.1.1 hj.1),← keep j hj.1]
      refine ⟨f,token,?_⟩
      intro x hx down
      rw [L.add x (L.slot ok.1.1 hx),← keep x hx]
      exact (mask.2 x (by rwa [ok.1.2.1.2])).1 down
    · exact e.copy.incoming keep ok.2.1 ht
  · intro i hi
    rw [e.width,mem_succ_iff] at hi
    rcases hi with rfl|hi
    · exact ⟨fun _ => D.point_equation n ok.1.2.1 U e.last,fun ne => (ne e.off).elim⟩
    obtain ⟨off,budget⟩ := e.old i hi
    by_cases old : D.bridge b i → D.bridge a i
    · exact ok.keep L e.copy keep hi off budget old
    push Not at old
    obtain ⟨root,last,black⟩ := (e.next i hi old.1).resolve_left old.2
    exact ⟨fun _ => cover i hi root last black,fun ne => (ne (off.trans root)).elim⟩

end Dots.Table
