import OMAStatements.S_mo_109191
import Mathlib
open Set TopologicalSpace
open OMA.S_mo_109191

private abbrev CSpace := ℕ → Bool
private def W (s : Set ℝ) := ∃ f : CSpace → ℝ, Continuous f ∧ Function.Injective f ∧ (f ⁻¹' s).Countable
private def smallG : Set (Set ℝ) := {s | s.Finite ∨ sᶜ.Countable}

private lemma small_not : ¬ Realizable smallG := by
  rintro ⟨t,ht⟩
  letI := t
  have ho (s : Set ℝ) (hs : IsOpen s) : s.Finite ∨ sᶜ.Countable := (ht s).2 hs.isGδ
  have localFin (x : ℝ) : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U.Finite := by
    obtain ⟨T,hO,hT,he⟩ := (ht {x}).1 (Or.inl (finite_singleton x))
    by_contra! hn
    have hc : (⋂₀ T)ᶜ.Countable := by
      rw [compl_sInter]
      apply Countable.sUnion
      · exact hT.image _
      · rintro _ ⟨U,hU,rfl⟩
        exact (ho U (hO U hU)).resolve_left (hn U (hO U hU) (sInter_subset_of_mem hU (he ▸ mem_singleton x)))
    have hc' : ({x} : Set ℝ)ᶜ.Countable := by rwa [he]
    exact not_countable_univ (α := ℝ) (by simpa using (countable_singleton x).union hc')
  choose U hU hx hfin using localFin
  let A : Set ℝ := ⋃ n : ℕ, U n
  have hc : A.Countable := countable_iUnion (fun n : ℕ => (hfin n).countable)
  rcases ho A (isOpen_iUnion fun n : ℕ => hU n) with hf | hc'
  · exact (Set.infinite_range_of_injective Nat.cast_injective) (hf.subset (by rintro _ ⟨n,rfl⟩; exact mem_iUnion.2 ⟨n,hx n⟩))
  · exact not_countable_univ (α := ℝ) (by simpa using hc.union hc')

private lemma approx_rules {X : Type} {R : Set (Set X) → Prop} (h : Characterizable R)
    (G : Set (Set X)) (ha : ∀ F : Finset (Set X), (∀ s ∈ F, s ∉ G) →
      ∃ H, R H ∧ G ⊆ H ∧ ∀ s ∈ F, s ∉ H) : R G := by
  obtain ⟨rules, hr⟩ := h
  apply (hr G).2
  intro r hmem hp
  by_contra! hn
  obtain ⟨H,hH,hGH,hF⟩ := ha r.conclusions hn
  obtain ⟨s,hs,hs'⟩ := (hr H).1 hH r hmem (hp.trans hGH)
  exact hF s hs hs'

private lemma cantor_open2 {U : Set CSpace} (ho : IsOpen U) (hu : U.Nonempty) : ¬ U.Countable := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨I,u,hI,hsub⟩ := isOpen_pi_iff.mp ho x hx
  let k := I.sup id + 1
  let f (p : CSpace) (n : ℕ) := if n < k then x n else p (n-k)
  have hf : Function.Injective f := by
    intro a b e; funext n
    simpa [f] using congrFun e (n+k)
  have hm : range f ⊆ U := by
    rintro _ ⟨p,rfl⟩
    apply hsub
    intro i hi
    have hh : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    simpa [f,hh] using (hI i hi).2
  intro hc
  have h : (univ : Set CSpace).Countable := by
    simpa using (hc.mono hm).preimage hf
  obtain ⟨g,hg⟩ := h.exists_eq_range (by exact univ_nonempty)
  have hv : (fun n => !(g n n)) ∈ range g := by rw [← hg]; trivial
  obtain ⟨i,hi⟩ := hv
  have eq := congrFun hi i
  cases hgi : g i i <;> simp [hgi] at eq

private lemma not_dense_gd2 {s : Set CSpace} (hc : s.Countable) (hd : Dense s) : ¬ IsGδ s := by
  intro hg
  have dc : Dense sᶜ := by
    apply dense_iff_inter_open.mpr
    intro U ho hu
    by_contra! hn
    apply cantor_open2 ho hu
    apply hc.mono
    intro x hx
    by_contra hs
    have hm : x ∈ U ∩ sᶜ := ⟨hx,hs⟩
    simpa [hn] using hm
  have h := (Dense.inter_of_Gδ hg hc.isGδ_compl hd dc).nonempty
  exact (Set.not_nonempty_empty (α := CSpace)) (by simpa using h)

private lemma transported {X Y : Type} [TopologicalSpace Y] [PolishSpace Y] (e : X ≃ Y) : PolishRealizable {s : Set X | IsGδ (e.symm ⁻¹' s)} := by
  letI := e.topologicalSpace
  let f : X ≃ₜ Y := e.homeomorph
  refine ⟨inferInstance,?_,?_⟩
  · exact f.isClosedEmbedding.polishSpace
  · intro s
    constructor
    · intro h
      have hp := IsGδ.preimage f.continuous h
      change IsGδ (e ⁻¹' (e.symm ⁻¹' s)) at hp
      simpa using hp
    · exact fun h => IsGδ.preimage f.symm.continuous h

private lemma necess (e : Equiv.Perm ℝ) (hc : {x | e x ≠ x}.Countable) {s : Set ℝ}
    (hu : ¬sᶜ.Countable) (hg : IsGδ (e ⁻¹' s)) : W s := by
  obtain ⟨U,hU,he⟩ := isGδ_iff_eq_iInter_nat.mp hg
  have hsub : sᶜ ⊆ {x | e x ≠ x} ∪ ⋃ n, (U n)ᶜ := by
    intro x hx
    by_cases h : e x = x
    · right
      have hh : x ∉ ⋂ n, U n := by rw [← he]; simpa [h] using hx
      simpa using hh
    · exact Or.inl h
  have hex : ∃ n, ¬(U n)ᶜ.Countable := by
    by_contra! hn
    exact hu ((hc.union (countable_iUnion hn)).mono hsub)
  obtain ⟨n,hn⟩ := hex
  obtain ⟨f,hf,cf,fi⟩ := (hU n).isClosed_compl.exists_nat_bool_injection_of_not_countable hn
  refine ⟨f,cf,fi,(hc.preimage fi).mono ?_⟩
  intro x hx hfix
  have hfx : f x ∈ e ⁻¹' s := by simpa only [mem_preimage,hfix] using hx
  rw [he] at hfx
  exact hf (mem_range_self x) (mem_iInter.mp hfx n)

private lemma trace_count (e : Equiv.Perm ℝ) (hc : {x | e x ≠ x}.Countable) {f : CSpace → ℝ} (fi : Function.Injective f) {s : Set ℝ} (hs : (f ⁻¹' s).Countable) : (f ⁻¹' (e ⁻¹' s)).Countable := by
  apply (hs.union (hc.preimage fi)).mono
  intro x hx
  by_cases h : e (f x) = f x
  · left; simpa only [mem_preimage,h] using hx
  · exact Or.inr h

private lemma transversal2 (A : ℕ → Set ℝ) (hA : ∀ n, (A n).Infinite) : ∃ g : ℕ → ℝ, Function.Injective g ∧ ∀ n, g n ∈ A n := by
  classical
  have ex (n : ℕ) (s : Finset ℝ) : ∃ x ∈ A n, x ∉ s := by
    by_contra! hn
    exact hA n (s.finite_toSet.subset hn)
  let pick (n : ℕ) (s : Finset ℝ) := (ex n s).choose
  let pool : ℕ → Finset ℝ := Nat.rec ∅ (fun n s => insert (pick n s) s)
  have step (n : ℕ) : pool n ⊆ pool (n+1) := Finset.subset_insert _ _
  have mono := monotone_nat_of_le_succ step
  let g (n : ℕ) := pick n (pool n)
  have neq {i j : ℕ} (h : i < j) : g i ≠ g j := by
    intro e
    have hm : g i ∈ pool (i+1) := Finset.mem_insert_self _ _
    exact (ex j (pool j)).choose_spec.2 (show g j ∈ pool j by rw [← e]; exact mono h hm)
  exact ⟨g,fun i j e => le_antisymm (le_of_not_gt (fun h => neq h e.symm)) (le_of_not_gt (fun h => neq h e)), fun n => (ex n _).choose_spec.1⟩

private lemma swapping2 {I : Type} [Countable I] (A B : I → Set ℝ) (ha : ∀ i, (A i).Infinite) (hb : ∀ i, (B i).Infinite) : ∃ e : Equiv.Perm ℝ, {x | e x ≠ x}.Countable ∧ ∀ i, ∃ x ∈ A i, e x ∈ B i := by
  classical
  letI : Encodable (I × Bool) := Encodable.ofCountable _
  let S (p : I × Bool) := if p.2 then B p.1 else A p.1
  let T (n : ℕ) := ((Encodable.decode (α := I × Bool) n).map S).getD univ
  have ht (n : ℕ) : (T n).Infinite := by
    unfold T
    cases Encodable.decode (α := I × Bool) n with
    | none => exact infinite_univ
    | some p => change (if p.2 then B p.1 else A p.1).Infinite; split <;> first | apply ha | apply hb
  obtain ⟨g,gi,gm⟩ := transversal2 T ht
  let f (p : I × Bool) := g (Encodable.encode p)
  have fi : Function.Injective f := gi.comp Encodable.encode_injective
  have fm (p : I × Bool) : f p ∈ S p := by simpa [T,f] using gm (Encodable.encode p)
  let flip (p : I × Bool) : I × Bool := (p.1,!p.2)
  let E (x : ℝ) := if h : x ∈ range f then f (flip h.choose) else x
  have ef (p : I × Bool) : E (f p) = f (flip p) := by
    have hp : f p ∈ range f := mem_range_self p
    dsimp only [E]; rw [dif_pos hp,fi hp.choose_spec]
  have inv : Function.Involutive E := by
    intro x
    by_cases h : x ∈ range f
    · obtain ⟨p,rfl⟩ := h
      simp [ef,flip]
    · have he : E x = x := dif_neg h
      rw [he,he]
  let e : Equiv.Perm ℝ := Function.Involutive.toPerm E inv
  refine ⟨e,(countable_range f).mono ?_,fun i => ⟨f (i,false), by simpa [S] using fm (i,false), ?_⟩⟩
  · intro x hx; by_contra hn; exact hx (show E x = x from dif_neg hn)
  · change E _ ∈ B i
    rw [ef]; simpa [flip,S] using fm (i,true)

private lemma approximation3 (F : Finset (Set ℝ)) (hh : ∀ s ∈ F, s ∉ smallG) :
    ∃ H, PolishRealizable H ∧ smallG ⊆ H ∧ ∀ s ∈ F, s ∉ H := by
  classical
  let J := {s : F // W s.val}
  have hw (j : J) : W j.val.val := j.property
  choose f cf fi fc using hw
  obtain ⟨K,hK,hbase⟩ := exists_countable_basis CSpace
  haveI := hK.to_subtype
  let A (i : J × K) := f i.1 '' i.2.val
  let B (i : J × K) := i.1.val.val
  have ha (i : J × K) : (A i).Infinite := by
    apply Set.Infinite.image (fi i.1).injOn
    have hne : i.2.val.Nonempty := by
      by_contra hn
      apply hbase.1
      exact (not_nonempty_iff_eq_empty.mp hn) ▸ i.2.property
    exact fun hf => cantor_open2 (hbase.2.isOpen i.2.property) hne hf.countable
  have hb (i : J × K) : (B i).Infinite := by
    intro h
    exact hh _ i.1.val.property (Or.inl h)
  obtain ⟨e,hc,hm⟩ := swapping2 A B ha hb
  let H : Set (Set ℝ) := {s | IsGδ (e ⁻¹' s)}
  have hpol : PolishRealizable H := transported e.symm
  refine ⟨H,hpol,?_,?_⟩
  · intro s hs
    rcases hs with hs|hs
    · exact (hs.preimage e.injective.injOn).isClosed.isGδ
    · change IsGδ (e ⁻¹' s)
      simpa only [preimage_compl,compl_compl] using (hs.preimage e.injective).isGδ_compl
  · intro s hs hg
    have w := necess e hc (by exact fun h => hh s hs (Or.inr h)) hg
    let j' : J := ⟨⟨s,hs⟩,w⟩
    apply not_dense_gd2 (trace_count e hc (fi j') (fc j')) _ (IsGδ.preimage (cf j') hg)
    apply dense_iff_inter_open.mpr
    intro U ho hu
    obtain ⟨x,hx⟩ := hu
    obtain ⟨V,hV,hxV,hVU⟩ := hbase.2.exists_subset_of_mem_open hx ho
    obtain ⟨_,⟨y,hy,rfl⟩,hey⟩ := hm (j',⟨V,hV⟩)
    exact ⟨y,hVU hy,hey⟩

theorem OMA.solution : type_of% @OMA.S_mo_109191.main := by
  have imp {H : Set (Set ℝ)} : PolishRealizable H → Realizable H := fun ⟨t,_,ht⟩ => ⟨t,ht⟩
  constructor <;> intro h
  · apply small_not (approx_rules (h ℝ) smallG _)
    intro F hF
    obtain ⟨H,hp,ha,hb⟩ := approximation3 F hF
    exact ⟨H,imp hp,ha,hb⟩
  · exact small_not (imp (approx_rules (h ℝ) smallG approximation3))
