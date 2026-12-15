import Dots.Lower.Append
import Dots.Lower.Ink

/-! The arithmetic birth certificate. Old edges have both endpoints on the
old page, so extending the assignment preserves their interpretation. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

structure BirthInk (a b : V) : Prop where
  copy : D.Copy a b id
  width : D.width b = succ (D.width a)
  tick : D.tick b (D.width a) = a
  off : D.off b (D.width a) = 0
  last : ¬ D.bridge b (D.width a)
  old : ∀ i ∈ D.width a, D.off b i = D.off a i ∧ D.bound b i = D.bound a i ∧
    (D.dark b i → D.dark a i) ∧ (D.bridge b i → D.bridge a i ∨
      D.off a i = 0 ∧ succ i = D.width a ∧ D.dark b (D.width a))
  q : D.q b = D.q a
  pin : ∀ i, D.pin b i ↔ D.pin a i
  same_bounds : ∀ i j, D.same a i j → i ∈ D.width a ∧ j ∈ D.width a
  down_bounds : ∀ i j, D.down a i j → i ∈ D.width a ∧ j ∈ D.width a
  ink : (D.dark b (D.width a) ∧ D.Ink b (D.same a) (fun i j =>
      D.down a i j ∨ i ∈ D.width a ∧ j = D.width a)) ∨
    (¬ D.dark b (D.width a) ∧ ∃ x ∈ D.width a, D.Ink b (D.same a) (fun i j =>
      D.down a i j ∨ i = x ∧ j = D.width a ∨
        i = D.width a ∧ j ∈ D.width a ∧ D.dark a j ∧ D.down a x j))

variable {D} {a b α v : V}

private theorem BirthInk.val (h : D.BirthInk a b) {edge : V → V → Prop}
    (ink : D.Ink b (D.same a) (fun i j => D.down a i j ∨ edge i j))
    (val : D.Val a α) (ok : Ok v) (dark : D.dark b (D.width a) → Dark v)
    (fresh : ∀ i j, edge i j → Below ((Assigned.extend α v) ‘ i) ((Assigned.extend α v) ‘ j)) :
    D.Val b (Assigned.extend α v) := by
  obtain ⟨asg,old,last⟩ := val.2.1.extend_spec v
  refine ink.val (by rwa [h.width]) ?_ ?_ ?_
  · intro i hi
    rw [h.width,mem_succ_iff] at hi
    rcases hi with rfl | hi
    · rw [last]
      exact ⟨ok,dark⟩
    rw [old i hi]
    obtain ⟨good,black⟩ := val.2.2.1 i hi
    exact ⟨good,fun d => black ((h.old i hi).2.2.1 d)⟩
  · intro i j e
    obtain ⟨hi,hj⟩ := h.same_bounds i j e
    rw [old i hi,old j hj]
    exact val.2.2.2.1 i j e
  · rintro i j (e | e)
    · obtain ⟨hi,hj⟩ := h.down_bounds i j e
      rw [old i hi,old j hj]
      exact val.2.2.2.2 i j e
    · exact fresh i j e

theorem BirthInk.append (h : D.BirthInk a b) : D.Append a b := by
  refine ⟨h.copy,h.width,h.tick,h.off,h.last,
    fun i hi => ⟨(h.old i hi).1,(h.old i hi).2.1⟩,
    fun i hi => (h.old i hi).2.2.2,h.q,h.pin,?_,?_⟩
  · intro black α v val ok dark cover
    obtain ⟨_,ink⟩ := h.ink.resolve_right (fun w => w.1 black)
    refine h.val ink val ok (fun _ => dark) ?_
    rintro i j ⟨hi,rfl⟩
    obtain ⟨_,old,last⟩ := val.2.1.extend_spec v
    rw [old i hi,last]
    exact cover _ (val.2.1.value_mem_range hi)
  · intro white
    obtain ⟨_,x,hx,ink⟩ := h.ink.resolve_left (fun d => white d.1)
    refine ⟨x,hx,?_⟩
    intro α v val ok low high
    refine h.val ink val ok (fun d => (white d).elim) ?_
    obtain ⟨_,old,last⟩ := val.2.1.extend_spec v
    rintro i j (⟨rfl,rfl⟩ | ⟨rfl,hj,d,e⟩)
    · rw [old _ hx,last]
      exact low
    · rw [last,old j hj]
      exact high j hj d e

end Dots.Table
