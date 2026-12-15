import Dots.Lower.Layout

/-! Transfer frozen masks and restoration promises by a single translation.
The transport does not assume that newly identified points were equal before. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

structure Copy (a b : V) (f : V → V) : Prop where
  tick : ∀ i ∈ D.width a, D.tick b (f i) = D.tick a i
  idx : ∀ i ∈ D.width a, D.idx b (f i) = D.idx a i
  below : ∀ i ∈ D.width a, ∀ j ∈ D.idx a i, D.add (D.off a i) j ∈ D.width a
  localWidth : ∀ i ∈ D.width a, D.width (D.tick a i) = D.idx a i
  shift : ∀ i ∈ D.width a, ∀ j ∈ D.idx a i,
    D.add (D.off b (f i)) j = f (D.add (D.off a i) j)

variable {D} {a b α η i : V} {f : V → V} {m n : Nat}

theorem Copy.incoming (h : D.Copy a b f)
    (keep : ∀ i ∈ D.width a, α ‘ i = η ‘ (f i)) (inc : D.Incoming a α)
    (hi : i ∈ D.width a) (p : V) (e : D.tick b (f i) = p) (j : V) (hj : D.Surface p j) :
    ∃ g, ⟨p,g⟩ₖ ∈ tokens (η ‘ (D.add (D.off b (f i)) j)) ∧
      ∀ x ∈ D.width p, D.down p x j → g ‘ x = η ‘ (D.add (D.off b (f i)) x) := by
  rw [h.tick i hi] at e
  have eq (x : V) (hx : x ∈ D.width p) : α ‘ (D.add (D.off a i) x) = η ‘ (D.add (D.off b (f i)) x) := by
    rw [← e, h.localWidth i hi] at hx
    rw [h.shift i hi x hx,keep _ (h.below i hi x hx)]
  obtain ⟨g,t,read⟩ := inc i hi p e j hj
  exact ⟨g,eq j hj.1 ▸ t, fun x hx hxj => (read x hx hxj).trans (eq x hx)⟩

theorem Copy.paid (h : D.Copy a b f) (L : D.Layout n) (ha : a ∈ D.pages)
    (keep : ∀ i ∈ D.width a, α ‘ i = η ‘ (f i)) (hi : i ∈ D.width a)
    (next : D.bridge b (f i) → D.bridge a i ∧ succ (f i) = f (succ i))
    (clip : ∀ c ∈ D.pages, D.q c < n → D.ctrl c ∈ D.bound b (f i) → D.q c < m ∧ D.ctrl c ∈ D.bound a i)
    (paid : D.Paid (D.Rest m) a α i) : D.Paid (D.Rest n) b η (f i) := by
  intro z hz
  rw [← keep i hi] at hz
  obtain ⟨p,β,⟨val,head,pre,mask,bridge⟩,r⟩ := paid z hz
  refine ⟨p,β,?_,r.restrict fun c hc small lt _ => clip c hc small lt⟩
  rw [Matches, h.idx i hi]
  refine ⟨val,head,?_,mask,?_⟩
  · intro j hj
    rw [h.shift i hi j hj,← keep _ (h.below i hi j hj)]
    exact pre j hj
  · intro br
    obtain ⟨old,eq⟩ := next br
    rw [eq, ← keep _ (L.bridge a ha i hi old)]
    exact bridge old

/-- The left surface is unchanged; every right dot has become hidden. -/
structure Splice (D : Table V) (a c b : V) : Prop where
  left : D.Copy a b id
  right : D.Copy c b (D.add (D.width a))
  split : ∀ i ∈ D.width b, i ∈ D.width a ∨ ∃ j ∈ D.width c, D.add (D.width a) j = i
  visible : ∀ i ∈ D.width a, D.off b i = D.off a i
  leftNext : ∀ i ∈ D.width a, D.bridge b i → D.bridge a i
  leftBound : ∀ i ∈ D.width a, D.bound b i = D.bound a i
  hidden : ∀ j ∈ D.width c, D.off b (D.add (D.width a) j) ≠ 0
  rightNext : ∀ j ∈ D.width c, D.bridge b (D.add (D.width a) j) →
    D.bridge c j ∧ succ (D.add (D.width a) j) = D.add (D.width a) (succ j)
  clip : ∀ j ∈ D.width c, ∀ x ∈ D.pages, D.ctrl x ∈ D.bound b (D.add (D.width a) j) →
    D.ctrl x ∈ D.ctrl c ∧ D.ctrl x ∈ D.bound c j
  q : D.q b = D.q a
  pin : ∀ i, D.pin b i ↔ D.pin a i

end Dots.Table
