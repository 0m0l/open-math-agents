import OMAStatements.S_mo_442553
import Mathlib
open Set Filter Topology OMA.S_mo_442553
private lemma can_inj (X : Type*) [TopologicalSpace X] : Function.Injective (canonical (X := X)) := by
  intro a b; induction a using Quotient.inductionOn with | _ x => induction b using Quotient.inductionOn with | _ y =>
  intro h; apply Quotient.sound; intro U hU
  let Q := DiscreteQuotient.ofIsClopen hU
  have e := congrArg (fun f : ProDiscrete X => f.val Q) h
  exact Quotient.exact e
private lemma compact_surj (X : Type*) [TopologicalSpace X] [CompactSpace X] : Function.Surjective (canonical (X := X)) := by
  intro a
  let F := fun Q : DiscreteQuotient X => Q.proj ⁻¹' {a.val Q}
  have hn (Q : DiscreteQuotient X) : (F Q).Nonempty := Q.proj_surjective (a.val Q)
  have hm : Monotone F := by
    intro A B h x hx; change A.proj x = a.val A at hx; change B.proj x = a.val B
    rw [← DiscreteQuotient.ofLE_proj h x, hx, a.property]
  have hc (Q) : IsClosed (F Q) := (Q.isClopen_preimage _).1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F (fun A B => ⟨A ⊓ B, hm inf_le_left, hm inf_le_right⟩) hn (fun Q => (hc Q).isCompact) hc
  exact ⟨Quotient.mk _ x, Subtype.ext (funext (mem_iInter.mp hx))⟩
private abbrev C := {s : Set ℝ // s.Countable}
private noncomputable def bits (s : C) (r : ℝ) : Bool := by classical exact decide (r ∈ s.val)
private noncomputable instance ct : TopologicalSpace C := TopologicalSpace.induced bits inferInstance
private lemma cone (Q : DiscreteQuotient C) : ∃ s : C, ∀ t : C, s.val ⊆ t.val → Q.proj t = Q.proj s := by
  by_contra! h; choose g hg hd using h
  let f (n : ℕ) := g^[n] (⟨∅, countable_empty⟩ : C)
  have hs (n) : f (n+1) = g (f n) := Function.iterate_succ_apply' ..
  have hm : Monotone (fun n => (f n).val) := monotone_nat_of_le_succ fun n => by rw [hs]; exact hg _
  let L : C := ⟨⋃ n, (f n).val, countable_iUnion fun n => (f n).property⟩
  have ht : Tendsto f atTop (𝓝 L) := by
    rw [show 𝓝 L = comap bits (𝓝 (bits L)) from nhds_induced .., tendsto_comap_iff]
    apply tendsto_pi_nhds.mpr; intro r; apply tendsto_nhds_of_eventually_eq
    by_cases hr : ∃ n, r ∈ (f n).val
    · obtain ⟨n,hn⟩ := hr; filter_upwards [eventually_ge_atTop n] with m hm'
      simp [bits, L, hm hm' hn, show ∃ k, r ∈ (f k).val from ⟨n,hn⟩]
    · filter_upwards with m; simp [bits, L, hr, show r ∉ (f m).val from fun e => hr ⟨_,e⟩]
  have he := (Q.proj_continuous.continuousAt.tendsto.comp ht) (isOpen_discrete _ |>.mem_nhds (Set.mem_singleton (Q.proj L)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  exact hd (f n) (by rw [← hs]; exact (hn (n+1) (by omega) : Q.proj (f (n+1)) = Q.proj L).trans (hn n le_rfl).symm)
private lemma bad : ¬ Function.Surjective (canonical (X := C)) := by
  choose s hs using cone
  let a : ProDiscrete C := ⟨fun Q => Q.proj (s Q), by
    intro A B h; let t : C := ⟨(s A).val ∪ (s B).val, (s A).property.union (s B).property⟩
    dsimp only; rw [← hs A t subset_union_left, DiscreteQuotient.ofLE_proj, hs B t subset_union_right]⟩
  intro sur; obtain ⟨x,hx⟩ := sur a
  induction x using Quotient.inductionOn with | _ x =>
  have hhx : x.val ≠ univ := fun e => not_countable_univ (e ▸ x.property : (univ : Set ℝ).Countable)
  obtain ⟨r,hr⟩ := (Set.ne_univ_iff_exists_notMem _).mp hhx
  let U : Set C := (fun z => bits z r) ⁻¹' {true}
  have hu : IsClopen U := (isClopen_discrete _).preimage ((continuous_apply r).comp (continuous_induced_dom : Continuous bits))
  let Q := DiscreteQuotient.ofIsClopen hu
  let t : C := ⟨insert r (s Q).val, (s Q).property.insert _⟩
  have e : Q.proj x = Q.proj t := (congrArg (fun z : ProDiscrete C => z.val Q) hx).trans (hs Q t (subset_insert ..)).symm
  have hh : x ∈ U ↔ t ∈ U := Quotient.exact e
  simpa [U,bits,t,hr] using hh
theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  classical
  constructor
  · intro X t c
    let e := Equiv.ofBijective _ ⟨can_inj X, compact_surj X⟩
    have hc : Continuous e := continuous_quot_lift _ (Continuous.subtype_mk (continuous_pi fun Q => Q.proj_continuous) _)
    exact ⟨hc.homeoOfEquivCompactToT2, rfl⟩
  · exact ⟨C, ct, bad⟩
