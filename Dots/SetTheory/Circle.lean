import Dots.SetTheory.Collection

/-! Limit stages in the cumulative hierarchy of an arbitrary model of ZF.
All ordinals, powersets and transitive closures below are internal to the model. -/

open scoped Dots

namespace ZFOA.Cumulative

open FFL FirstOrder SetTheory TransitiveClosure

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {α β κ X Y : V}

theorem subset_stage_of_mem (hκ : IsOrdinal κ) (hx : X ∈ stage κ) : X ⊆ stage κ := by
  obtain ⟨α, lt, sub⟩ := (mem_stage_iff hκ).mp hx
  exact subset_trans sub (stage_mono hκ lt)

theorem stage_transitive (hκ : IsOrdinal κ) : IsTransitive (stage κ) :=
  ⟨fun _ => subset_stage_of_mem hκ⟩

/-- Subsets of a member have the same strict stage bound. -/
theorem mem_stage_of_subset (hκ : IsOrdinal κ) (hy : Y ∈ stage κ) (sub : X ⊆ Y) :
    X ∈ stage κ := by
  obtain ⟨α, lt, bound⟩ := (mem_stage_iff hκ).mp hy
  exact (mem_stage_iff hκ).mpr ⟨α, lt, subset_trans sub bound⟩

theorem mem_stage_succ_iff (hα : IsOrdinal α) : X ∈ stage (succ α) ↔ X ⊆ stage α := by
  rw [mem_stage_iff hα.succ]
  refine ⟨?_, fun sub => ⟨α, mem_succ_self α, sub⟩⟩
  rintro ⟨β, lt, sub⟩
  rcases mem_succ_iff.mp lt with eq | lt
  · exact eq ▸ sub
  · exact subset_trans sub (stage_mono hα lt)

theorem ordinal_subset_stage (hα : IsOrdinal α) : α ⊆ stage α := by
  refine transfinite_induction (fun a : V => a ⊆ stage a) (by definability_only) ?_ ⟨α, hα⟩
  intro a ih b hb
  exact (mem_stage_iff a.ordinal).mpr ⟨b, hb, ih ⟨b, IsOrdinal.of_mem hb⟩ hb⟩

theorem omega_mem_stage (hκ : IsOrdinal κ) (hω : (ω : V) ∈ κ) : (ω : V) ∈ stage κ :=
  ordinal_subset_stage hκ _ hω

/-- Even at successor stages the internal transitive closure stays below
    the original bound: the bounding stage is itself transitive. -/
theorem transClosure_mem_stage (hκ : IsOrdinal κ) (hx : X ∈ stage κ) :
    transClosure X ∈ stage κ := by
  obtain ⟨α, lt, sub⟩ := (mem_stage_iff hκ).mp hx
  have bound := transClosure_monotonic sub
  rw [transClosure_eq_self_iff.mpr (stage_transitive (IsOrdinal.of_mem lt))] at bound
  exact (mem_stage_iff hκ).mpr ⟨α, lt, bound⟩

theorem sUnion_mem_stage (hκ : IsOrdinal κ) (hx : X ∈ stage κ) : ⋃ˢ X ∈ stage κ := by
  refine mem_stage_of_subset hκ (transClosure_mem_stage hκ hx) ?_
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
  exact isTransitive_transClosure.mem_trans hzy (self_subset_transClosure _ hy)

/-- A nonzero ordinal closed under the model's successor operation. -/
structure IsLimit (κ : V) : Prop where
  ordinal : IsOrdinal κ
  nonempty : IsNonempty κ
  succ_mem : ∀ α ∈ κ, succ α ∈ κ

theorem mem_limit_stage_iff (hκ : IsLimit κ) : X ∈ stage κ ↔ ∃ α ∈ κ, X ∈ stage α := by
  have ord := hκ.ordinal
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨α, lt, sub⟩ := (mem_stage_iff ord).mp hx
    exact ⟨succ α, hκ.succ_mem α lt, (mem_stage_succ_iff (IsOrdinal.of_mem lt)).mpr sub⟩
  · rintro ⟨α, lt, hx⟩
    exact stage_mono ord lt _ hx

theorem power_mem_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) : power X ∈ stage κ := by
  have ord := hκ.ordinal
  obtain ⟨α, lt, hx'⟩ := (mem_limit_stage_iff hκ).mp hx
  refine (mem_stage_iff ord).mpr ⟨α, lt, fun y hy => ?_⟩
  exact mem_stage_of_subset (IsOrdinal.of_mem lt) hx' (mem_power_iff.mp hy)

theorem common_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) (hy : Y ∈ stage κ) :
    ∃ α ∈ κ, X ∈ stage α ∧ Y ∈ stage α := by
  have ord := hκ.ordinal
  obtain ⟨α, ha, hx'⟩ := (mem_limit_stage_iff hκ).mp hx
  obtain ⟨β, hb, hy'⟩ := (mem_limit_stage_iff hκ).mp hy
  rcases ord.trichotomy α ha β hb with lt | eq | gt
  · exact ⟨β, hb, stage_mono (IsOrdinal.of_mem hb) lt _ hx', hy'⟩
  · exact ⟨β, hb, eq ▸ hx', hy'⟩
  · exact ⟨α, ha, hx', stage_mono (IsOrdinal.of_mem ha) gt _ hy'⟩

theorem pair_mem_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) (hy : Y ∈ stage κ) :
    ({X, Y} : V) ∈ stage κ := by
  obtain ⟨α, lt, ha, hb⟩ := common_stage hκ hx hy
  refine (mem_stage_iff hκ.ordinal).mpr ⟨α, lt, ?_⟩
  intro z hz
  rcases mem_insert.mp hz with eq | hz
  · exact eq.symm ▸ ha
  · exact (mem_singleton_iff.mp hz).symm ▸ hb

theorem singleton_mem_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) : ({X} : V) ∈ stage κ :=
  mem_stage_of_subset hκ.ordinal (pair_mem_stage hκ hx hx) (by simp)

theorem kpair_mem_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) (hy : Y ∈ stage κ) :
    ⟨X, Y⟩ₖ ∈ stage κ :=
  pair_mem_stage hκ (singleton_mem_stage hκ hx) (pair_mem_stage hκ hx hy)

theorem union_mem_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) (hy : Y ∈ stage κ) :
    X ∪ Y ∈ stage κ := by
  have hp := pair_mem_stage hκ hx hy
  rw [pair_eq_doubleton] at hp
  exact sUnion_mem_stage hκ.ordinal hp

theorem prod_mem_stage (hκ : IsLimit κ) (hx : X ∈ stage κ) (hy : Y ∈ stage κ) :
    X ×ˢ Y ∈ stage κ :=
  mem_stage_of_subset hκ.ordinal (power_mem_stage hκ (power_mem_stage hκ
    (union_mem_stage hκ hx hy))) sep_subset

/-! Cofinality. Iteration must run through the model's entire ω, not just
    the externally standard finite successors. -/

private def iterBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. y = x”
  succ := “y z i x. !succ.dfn y z”

private noncomputable def iterSucc : NaturalNumberRec.Construction V iterBlueprint where
  zero := fun v => v 0
  succ := fun _ _ z => succ z
  zero_defined := ⟨fun v => by aesop⟩
  succ_defined := ⟨fun v => succ.defined.eval_iff ![v 0, v 1]⟩

private theorem iterSucc_definable (α : V) : ℒₛₑₜ-function₁ iterSucc.result ![α] := by
  refine ⟨⟨iterBlueprint.resultDef.emb/[#0, #1, &α], ?_⟩⟩
  intro v
  simp [iterSucc.result_defined (V := V).iff ![v 0, v 1, α]]
  simp [Matrix.vec_single_eq_const]

open Replacement in
theorem exists_limit_gt (hα : IsOrdinal α) : ∃ κ : V, IsLimit κ ∧ α ∈ κ := by
  let f := iterSucc.result ![α]
  have hf : ℒₛₑₜ-function₁ f := iterSucc_definable α
  have zero : f 0 = α := iterSucc.result_zero ![α]
  have step (n : V) (hn : n ∈ (ω : V)) : f (succ n) = succ (f n) :=
    iterSucc.result_succ ![α] hn
  have ord : ∀ n ∈ (ω : V), IsOrdinal (f n) := by
    refine naturalNumber_induction (fun n => IsOrdinal (f n)) (by definability_only) ?_ ?_
    · rwa [zero]
    · intro n hn ih
      rw [step n hn]
      exact ih.succ
  let κ := ⋃ˢ repl f hf (ω : V)
  have ordκ : IsOrdinal κ := by
    apply IsOrdinal.sUnion
    intro β hb
    obtain ⟨n, hn, eq⟩ := (repl_spec hf).mp hb
    exact eq.symm ▸ ord n hn
  have below : α ∈ κ := by
    refine mem_sUnion_iff.mpr ⟨_, (repl_spec hf).mpr ⟨succ 0, ω_succ_closed zero_mem_ω, rfl⟩, ?_⟩
    rw [step _ zero_mem_ω, zero]
    exact mem_succ_self α
  refine ⟨κ, ⟨ordκ, ⟨α, below⟩, ?_⟩, below⟩
  intro β hb
  obtain ⟨γ, hγ, hβγ⟩ := mem_sUnion_iff.mp hb
  obtain ⟨n, hn, eq⟩ := (repl_spec hf).mp hγ
  have hβ : IsOrdinal β := IsOrdinal.of_mem hb
  have hfn := ord n hn
  refine mem_sUnion_iff.mpr ⟨_, (repl_spec hf).mpr ⟨succ n, ω_succ_closed hn, rfl⟩, ?_⟩
  rw [step n hn, mem_succ_iff, ← IsOrdinal.subset_iff, SetTheory.Ordinal.subset_succ_iff]
  exact eq ▸ hβγ

theorem exists_limit_stage (X : V) : ∃ κ : V, IsLimit κ ∧ (ω : V) ∈ κ ∧ X ∈ stage κ := by
  obtain ⟨α, hα, hx⟩ := exists_stage X
  obtain ⟨δ, ord, ha, hw⟩ : ∃ δ : V, IsOrdinal δ ∧ α ⊆ δ ∧ (ω : V) ⊆ δ := by
    rcases IsOrdinal.subset_or_supset α (ω : V) with h | h
    · exact ⟨ω, inferInstance, h, subset_refl _⟩
    · exact ⟨α, hα, subset_refl _, h⟩
  obtain ⟨κ, hκ, lt⟩ := exists_limit_gt ord
  have h := hκ.ordinal
  have mem {β : V} (hb : IsOrdinal β) (sub : β ⊆ δ) : β ∈ κ := by
    rcases IsOrdinal.subset_iff.mp sub with eq | lt'
    · exact eq.symm ▸ lt
    · exact h.toIsTransitive.mem_trans lt' lt
  exact ⟨κ, hκ, mem inferInstance hw, stage_mono h (mem hα ha) _ hx⟩

end ZFOA.Cumulative

namespace ZFOA.Circle

open FFL FirstOrder SetTheory TransitiveClosure Cumulative

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {κ D f : V}

/-- Graphs of functions from a model-natural ordinal to `D`. A single power
    set bounds all arities, including nonstandard ones. -/
noncomputable def tuples (D : V) : V :=
  {f ∈ power ((ω : V) ×ˢ D) ; ∃ n ∈ (ω : V), f ∈ D ^ n}

theorem mem_tuples_iff : f ∈ tuples D ↔ ∃ n ∈ (ω : V), f ∈ D ^ n := by
  refine ⟨fun h => (mem_sep_iff.mp h).2, fun h => mem_sep_iff.mpr ⟨?_, h⟩⟩
  obtain ⟨n, hn, hf⟩ := h
  exact mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function hf)
    (prod_subset_prod_of_subset (IsTransitive.ω.transitive _ hn) (subset_refl D)))

noncomputable def I (D : V) : V := (ω : V) ×ˢ tuples D

def tuples.dfn : SetTheorySemisentence 2 :=
  f“t D. ∀ f, f ∈ t ↔ ∃ w, !isω w ∧ ∃ n ∈ w, f ∈ !function.dfn D n”

instance tuples.defined : ℒₛₑₜ-function₁[V] tuples via tuples.dfn :=
  ⟨fun v => by simp [tuples.dfn, mem_ext_iff (y := tuples (v 1)), mem_tuples_iff]⟩

instance tuples.definable : ℒₛₑₜ-function₁[V] tuples := tuples.defined.to_definable

instance I.definable : ℒₛₑₜ-function₁[V] I := by unfold I; definability_only

theorem I_mem_stage (hκ : IsLimit κ) (hω : (ω : V) ∈ κ) (hd : D ∈ stage κ) :
    I D ∈ stage κ := by
  have hw := omega_mem_stage hκ.ordinal hω
  exact prod_mem_stage hκ hw (mem_stage_of_subset hκ.ordinal
    (power_mem_stage hκ (prod_mem_stage hκ hw hd)) sep_subset)

end ZFOA.Circle
