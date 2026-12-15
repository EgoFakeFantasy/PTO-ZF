import Dots.Game
import Dots.Game.Closure
import Dots.Game.Shape

/-! Each birth is named by its index in the immutable bookmark list. Aliasing
preserves these names. Names also determine colours, owning slots, and the
names in the preceding strip; the strip need not be pointwise aliased. -/
namespace Dots

variable {n i j k t : Nat} {a b : State} {p r : Page} {past : List Page}
  {z w : Dot} {x : Option Nat}

/-- A name determines the same frozen page, even in two different copies. -/
theorem Page.Shape.shared (hp : p.Shape past n) (hr : r.Shape past n)
    (hi : p.dots[i]? = some z) (hj : r.dots[j]? = some w) (ht : z.tick = w.tick) :
    ∃ s, past[z.tick]? = some s ∧ z.off + s.width = i ∧ w.off + s.width = j ∧
      p.Copies s z.off ∧ r.Copies s w.off := by
  obtain ⟨_,s,hs,ei,_,ci⟩ := hp.dot hi
  obtain ⟨_,u,hu,ej,_,cj⟩ := hr.dot hj
  rw [← ht,hs] at hu
  cases Option.some.inj hu
  exact ⟨s,hs,ei,ej,ci,cj⟩

theorem Page.Shape.same_slot (hp : p.Shape past n) (hr : r.Shape past n)
    (hi : p.dots[i]? = some z) (hj : r.dots[j]? = some w) (ht : z.tick = w.tick) :
    i - z.off = j - w.off := by
  obtain ⟨_,_,ei,ej,_⟩ := hp.shared hr hi hj ht
  rw [← ei,← ej,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem Page.Shape.same_prefix (hp : p.Shape past n) (hr : r.Shape past n)
    (hi : p.dots[i]? = some z) (hj : r.dots[j]? = some w) (ht : z.tick = w.tick)
    (hk : k < i - z.off) :
    ∃ u v, p.dots[z.off+k]? = some u ∧ r.dots[w.off+k]? = some v ∧
      u.tick = v.tick ∧ u.black = v.black := by
  obtain ⟨s,_,ei,_,ci,cj⟩ := hp.shared hr hi hj ht
  rw [← ei,Nat.add_sub_cancel_left] at hk
  have hs : s.dots[k]? = some s.dots[k] := List.getElem?_eq_getElem hk
  obtain ⟨u,hu,tu,bu,_⟩ := ci hs
  obtain ⟨v,hv,tv,bv,_⟩ := cj hs
  exact ⟨u,v,hu,hv,tu.trans tv.symm,bu.trans bv.symm⟩

/-- Aliases are in range and have the same birth. -/
def Page.Origin (p : Page) : Prop :=
  ∀ ⦃i j⦄, (i,j) ∈ p.graph.same →
    ∃ z w, p.dots[i]? = some z ∧ p.dots[j]? = some w ∧ z.tick = w.tick

theorem Page.Origin.same_tick (hp : p.Origin) (hi : p.dots[i]? = some z)
    (hj : p.dots[j]? = some w) (h : (i,j) ∈ p.graph.same) : z.tick = w.tick := by
  obtain ⟨u,v,hu,hv,ht⟩ := hp h
  rw [hi] at hu
  rw [hj] at hv
  rwa [Option.some.inj hu,Option.some.inj hv]

private theorem Page.Origin.saturate {glue arrows : Edges} {m : Nat}
    (hg : p.graph = Graph.saturate m glue arrows) (hm : p.width = m)
    (h : ∀ {i j}, (i,j) ∈ glue →
      ∃ z w, p.dots[i]? = some z ∧ p.dots[j]? = some w ∧ z.tick = w.tick) : p.Origin := by
  intro i j hij
  rw [hg] at hij
  obtain ⟨hi,hj⟩ := Graph.same_bounds hij
  rw [← hm] at hi hj
  have he : Equivalence (fun x y : Nat => p.dots[x]?.map Dot.tick = p.dots[y]?.map Dot.tick) :=
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  refine ⟨_,_,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,?_⟩
  have ht := Graph.same_elim he (glue := glue) (arrows := arrows) (n := m) (by
    intro x y hxy
    obtain ⟨u,v,hu,hv,ht⟩ := h hxy
    simp [hu,hv,ht]) hij
  simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using ht

private theorem keepDot (hi : p.dots[i]? = some z) (more : List Dot) :
    getElem? (p.dots ++ more) i = some z := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi]

private theorem Page.Origin.keep (hp : p.Origin) (h : (i,j) ∈ p.graph.same)
    (more : List Dot) : ∃ z w, getElem? (p.dots ++ more) i = some z ∧
      getElem? (p.dots ++ more) j = some w ∧ z.tick = w.tick := by
  obtain ⟨z,w,hi,hj,ht⟩ := hp h
  exact ⟨z,w,keepDot hi more,keepDot hj more,ht⟩

private theorem insertDot (hi : p.dots[i]? = some z) (r : Page) (q : Nat) :
    getElem? (r.dots ++ p.dots.map (Dot.inside r.width q)) (r.width+i) = some (z.inside r.width q) := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_map,hi]
  rfl

/-- Prefix glue uses the matching pivot births; ideal glue uses the physical
copy of the whole restored page. -/
theorem Page.Origin.paste (hr : r.Origin) (hp : p.Origin) {off d : Nat}
    (copies : p.Copies r d) (support : ∀ {k}, k < j →
      ∃ u v, r.dots[k]? = some u ∧ p.dots[off+k]? = some v ∧ u.tick = v.tick)
    (q : Nat) : (r.paste p off d j q).Origin := by
  apply Page.Origin.saturate rfl (by simp [Page.paste, Page.width])
  intro x y h
  dsimp only [Page.paste] at h ⊢
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact hr.keep h _
  · obtain ⟨⟨i,l⟩,hil,e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨u,v,hi,hl,ht⟩ := hp hil
    exact ⟨_,_,insertDot hi r q,insertDot hl r q,ht⟩
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨u,v,hu,hv,ht⟩ := support (List.mem_range.mp hk)
    exact ⟨_,_,keepDot hu _,insertDot hv r q,ht⟩
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    cases e
    have hk' := List.mem_range.mp (List.mem_filter.mp hk).1
    have hu : r.dots[x]? = some r.dots[x] := List.getElem?_eq_getElem hk'
    obtain ⟨v,hv,ht,_⟩ := copies hu
    exact ⟨_,_,keepDot hu _,insertDot hv r q,ht.symm⟩

/-- Birth colours are shared by the current page and all saved pages. -/
def Page.Coloured (p : Page) (c : Nat → Bool) : Prop :=
  ∀ z ∈ p.dots, z.black = c z.tick

structure State.Origin (a : State) (n : Nat) : Prop where
  shape : a.Shape n
  now : a.now.Origin
  past : ∀ {t : Nat} {p : Page}, a.past[t]? = some p → p.Origin
  colours : ∃ c, a.now.Coloured c ∧ ∀ p ∈ a.past, p.Coloured c

theorem seed_origin (n : Nat) : (seed n).Origin n := by
  refine ⟨seed_shape n, ?_, ?_, fun _ => false, ?_, ?_⟩ <;> simp [seed,Page.Origin,Page.Coloured]

theorem State.Origin.same_tick (ha : a.Origin n) (hi : a.now.dots[i]? = some z)
    (hj : a.now.dots[j]? = some w) (h : (i,j) ∈ a.now.graph.same) : z.tick = w.tick :=
  ha.now.same_tick hi hj h

theorem State.Origin.same_black (ha : a.Origin n) (hi : a.now.dots[i]? = some z)
    (hj : a.now.dots[j]? = some w) (h : (i,j) ∈ a.now.graph.same) : z.black = w.black := by
  obtain ⟨c,hc,_⟩ := ha.colours
  rw [hc z (List.mem_of_getElem? hi),hc w (List.mem_of_getElem? hj),ha.same_tick hi hj h]

theorem State.Origin.same_slot (ha : a.Origin n) (hi : a.now.dots[i]? = some z)
    (hj : a.now.dots[j]? = some w) (h : (i,j) ∈ a.now.graph.same) : i - z.off = j - w.off :=
  ha.shape.now.same_slot ha.shape.now hi hj (ha.same_tick hi hj h)

private theorem Page.Coloured.fresh {c : Nat → Bool} (hc : p.Coloured c)
    (hp : p.Shape past n) (colour : Bool) :
    p.Coloured (fun t => if t = past.length then colour else c t) := by
  intro z hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨_,s,hs,_⟩ := hp.dot hi
  have ht : z.tick < past.length := (List.getElem?_eq_some_iff.mp hs).choose
  simpa only [ht.ne, ↓reduceIte] using hc z hz

theorem Page.Coloured.paste {c : Nat → Bool} (hr : r.Coloured c) (hp : p.Coloured c)
    (off d j q : Nat) : (r.paste p off d j q).Coloured c := by
  intro z hz
  dsimp only [Page.paste] at hz
  rcases List.mem_append.mp hz with h | h
  · exact hr z h
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact hp w hw

theorem State.Origin.control (ha : a.Origin n) {q : Nat} {pin : Option Nat}
    (hq : q ≤ n) (hp : ∀ {i}, pin = some i → i < a.now.width) :
    (a.control q pin).Origin n :=
  ⟨ha.shape.control hq hp,ha.now,ha.past,ha.colours⟩

theorem State.Origin.push (ha : a.Origin n) (x : Option Nat) : (a.push n x).Origin n := by
  refine ⟨ha.shape.push x,?_,?_,?_⟩
  · apply Page.Origin.saturate rfl (by simp [State.push,Page.width])
    exact fun h => ha.now.keep h _
  · intro t p ht
    have hm := List.mem_of_getElem? ht
    dsimp only [State.push] at hm
    rcases List.mem_append.mp hm with hp | hp
    · obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hp
      exact ha.past hl
    · cases List.mem_singleton.mp hp
      exact ha.now
  · obtain ⟨c,hc,cs⟩ := ha.colours
    refine ⟨fun t => if t = a.past.length then x.isNone else c t,?_,?_⟩
    · intro z hz
      dsimp only [State.push] at hz
      rcases List.mem_append.mp hz with h | h
      · exact hc.fresh ha.shape.now _ z h
      · rw [List.mem_singleton.mp h]
        simp
    · intro p hp
      dsimp only [State.push] at hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp h
        exact (cs p h).fresh (ha.shape.past ht) _
      · rw [List.mem_singleton.mp h]
        exact hc.fresh ha.shape.now _

theorem State.Origin.batch (ha : a.Origin n) (x : Option Nat) (k : Nat) :
    (a.batch n x k).Origin n := by
  induction k with
  | zero => exact ha
  | succ k ih => exact ih.push _

theorem State.Origin.write (ha : a.Origin n) (h : a.write n x k = some b) : b.Origin n := by
  obtain ⟨_,_,rfl⟩ := State.write_spec h
  exact (ha.control ((Nat.sub_le _ 1).trans ha.shape.now.q) ha.shape.now.pin).batch x (k+1)

theorem State.Origin.descend (ha : a.Origin n) (h : a.descend n i = some b) : b.Origin n := by
  obtain ⟨hi,_,rfl⟩ := State.descend_spec h
  exact ha.control le_rfl (fun he => Option.some.inj he ▸ hi)

theorem State.Origin.fold (ha : a.Origin n) (h : a.fold i t = some b) : b.Origin n := by
  have shape := ha.shape.fold h
  obtain ⟨key,mark,r,pivot,hi,hm,hr,hp,_,ho,hs,_,rfl⟩ := State.fold_spec h
  obtain ⟨_,s,ht,_,_,copies⟩ := ha.shape.now.dot hm
  rw [hr] at ht
  cases Option.some.inj ht
  obtain ⟨v,hv,tv,_⟩ := copies hp
  have he := (ha.same_tick hi hv (List.contains_iff_mem.mp hs)).trans tv
  refine ⟨shape,?_,ha.past,?_⟩
  · apply (ha.past hr).paste ha.now copies
    intro k hk
    obtain ⟨u,w,hu,hw,htu,_⟩ := ha.shape.now.same_prefix (ha.shape.past hr) hi hp he hk
    rw [ho,Nat.zero_add] at hw
    exact ⟨w,u,hw,hu,htu.symm⟩
  · obtain ⟨c,hc,cs⟩ := ha.colours
    exact ⟨c,(cs r (List.mem_of_getElem? hr)).paste hc _ _ _ _,cs⟩

theorem State.Origin.step (ha : a.Origin n) (h : Step n b a) : b.Origin n := by
  rcases h.cases with ⟨_,hd⟩ | ⟨_,_,hw⟩ | ⟨_,_,hf⟩
  · exact ha.descend hd
  · exact ha.write hw
  · exact ha.fold hf

end Dots
