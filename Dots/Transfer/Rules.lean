import Dots.Transfer.Signature

/-! The numerical certificate. All assertions below quantify only over
numbers. No valuation, accessibility or set-theoretic induction is transferred. -/
namespace Dots.Ops
open FFL FirstOrder
variable {M : Type} [ORingStructure M] (A : Ops M)

def Copy (a b : M) (f : M → M) : Prop := ∀ i, i < A.width a →
  A.tick b (f i) = A.tick a i ∧ A.idx b (f i) = A.idx a i ∧
  A.width (A.tick a i) = A.idx a i ∧ ∀ j, j < A.idx a i →
    A.off a i + j < A.width a ∧ A.off b (f i) + j = f (A.off a i + j)

def Cut (a b : M) : Prop :=
  A.node b ∧ A.width b = A.width a ∧ A.Copy a b id ∧
  (∀ i, i < A.width a → (A.dark b i ↔ A.dark a i) ∧ A.off b i = A.off a i ∧
    A.bound b i = A.bound a i ∧ (A.bridge b i → A.bridge a i)) ∧
  ∀ i j, (A.same b i j → A.same a i j) ∧ (A.down b i j → A.down a i j)

def Join (p c z : M) : Prop :=
  A.node p ∧ A.node c ∧ A.node z ∧ A.Copy p z id ∧ A.Copy c z (A.width p + ·) ∧
  (∀ i, i < A.width z → i < A.width p ∨ ∃ j, j < A.width c ∧ A.width p + j = i) ∧
  (∀ i, i < A.width p → A.off z i = A.off p i ∧ (A.bridge z i → A.bridge p i) ∧
    A.bound z i = A.bound p i) ∧
  (∀ j, j < A.width c → ¬ A.off z (A.width p+j) = 0) ∧
  (∀ j, j < A.width c → A.bridge z (A.width p+j) →
    A.bridge c j ∧ A.width p+j+1 = A.width p+(j+1)) ∧
  (∀ j, j < A.width c → ∀ x, A.node x → A.ctrl x < A.bound z (A.width p+j) →
    A.ctrl x < A.ctrl c ∧ A.ctrl x < A.bound c j) ∧
  A.ctrl z = A.ctrl p ∧ ∀ i, A.pin z i ↔ A.pin p i

def Trace (w : M) (input output : M → M → Prop) : Prop := ∃ g,
  (∀ i j, i < w → j < w → A.link (A.stage g 0) i j → input i j) ∧
  (∀ k i j, k < w → i < w → j < w → A.link (A.stage g (k+1)) i j →
    A.link (A.stage g k) i j ∨ A.link (A.stage g k) i k ∧ A.link (A.stage g k) k j) ∧
  ∀ i j, output i j → i < w ∧ j < w ∧ A.link (A.stage g w) i j

def Ink (b : M) (glue arrow : M → M → Prop) : Prop :=
  A.node b ∧ A.Trace (A.width b) (fun i j => i = j ∨ glue i j ∨ glue j i) (A.same b) ∧
  A.Trace (A.width b) (fun i j => ∃ x y, arrow x y ∧ A.same b i x ∧ A.same b y j) (A.down b)

def Birth (a b : M) : Prop :=
  A.Copy a b id ∧ A.width b = A.width a + 1 ∧ A.tick b (A.width a) = a ∧
  A.off b (A.width a) = 0 ∧ (¬ A.bridge b (A.width a)) ∧
  (∀ i, i < A.width a → A.off b i = A.off a i ∧ A.bound b i = A.bound a i ∧
    (A.dark b i → A.dark a i) ∧ (A.bridge b i → A.bridge a i ∨
      A.off a i = 0 ∧ i+1 = A.width a ∧ A.dark b (A.width a))) ∧
  A.ctrl b = A.ctrl a ∧ (∀ i, A.pin b i ↔ A.pin a i)

def Append (a b : M) : Prop := A.node a ∧ A.Birth a b ∧
  ((A.dark b (A.width a) ∧ A.Ink b (A.same a) (fun i j =>
    A.down a i j ∨ i < A.width a ∧ j = A.width a)) ∨
   ((¬ A.dark b (A.width a)) ∧ ∃ x, x < A.width a ∧ A.Ink b (A.same a) (fun i j =>
    A.down a i j ∨ i = x ∧ j = A.width a ∨
      i = A.width a ∧ j < A.width a ∧ A.dark a j ∧ A.down a x j)))

def Old (E : M → M → M → Prop) (p c x y : M) : Prop :=
  (x < A.width p ∧ y < A.width p ∧ E p x y) ∨ ∃ u v, u < A.width c ∧ v < A.width c ∧
    E c u v ∧ x = A.width p + u ∧ y = A.width p + v

def Glue (a i t p c x y : M) : Prop :=
  A.Old A.same p c x y ∨
  (x < A.width p ∧ x < A.idx a i ∧ A.off a i+x < A.width c ∧ y = A.width p+(A.off a i+x)) ∨
  (x < A.width p ∧ A.down p x (A.idx a i) ∧ A.off a t+x < A.width c ∧ y = A.width p+(A.off a t+x))

def Arrow (a i p c x y : M) : Prop :=
  A.Old A.down p c x y ∨
  (x < A.width p ∧ A.bridge a i ∧ i+1 < A.width c ∧ y = A.width p+(i+1))

def Split (p c z : M) : Prop :=
  (∀ i, i < A.width p → i < A.width z ∧ (A.dark z i → A.dark p i)) ∧
  (∀ j, j < A.width c → A.width p+j < A.width z ∧ ¬ (A.width p+j < A.width p) ∧
    (A.dark z (A.width p+j) → A.dark c j)) ∧
  ∀ i j, i < A.width c → j < A.width c → A.width p+i = A.width p+j → i = j

def Fold (a z : M) : Prop := ∃ c i t p,
  A.Cut a c ∧ i < A.width a ∧ t < A.width a ∧ A.node p ∧ A.tick a t = p ∧
  A.idx a i < A.width p ∧ A.off p (A.idx a i) = 0 ∧ A.same a i (A.off a t + A.idx a i) ∧
  A.ctrl c < A.ctrl a ∧ A.ctrl c < A.bound a i ∧ A.ctrl c < A.ctrl p ∧
  A.Join p c z ∧ A.Split p c z ∧ A.Ink z (A.Glue a i t p c) (A.Arrow a i p c)

def Writes (a z : M) : Prop := ∃ k f,
  A.seq f k = z ∧ A.Cut a (A.seq f 0) ∧ A.ctrl (A.seq f 0) < A.ctrl a ∧
  (∀ i, A.pin (A.seq f 0) i ↔ A.pin a i) ∧
  ∀ i, i < k → A.Append (A.seq f i) (A.seq f (i+1))

def Drops (a z : M) : Prop := A.Cut a z ∧ ∃ i, A.pin z i ∧ ∀ j, A.pin a j → A.down a i j

def Basic : Prop := ∀ a, A.node a →
  (∀ i, i < A.width a → A.off a i = 0 → A.idx a i = i) ∧
  (∀ i, i < A.width a → A.bridge a i → i+1 < A.width a) ∧
  (∀ i, A.pin a i → i < A.width a) ∧ (∀ i j, A.pin a i → A.pin a j → i = j)

def Cases : Prop := ∀ a z, A.node a → A.edge z a → A.Drops a z ∨ A.Writes a z ∨ A.Fold a z

end Dots.Ops
