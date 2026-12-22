import OMAStatements.S_mo_471676

open OMA.S_mo_471676
open Filter
open scoped BigOperators Topology

namespace OMA.P_mo_471676

variable {K : Type} {R : Filtration K}

lemma lin_single (f : K → ℝ) (x : K) (c : ℝ) :
    linearize f (Finsupp.single x c) = c * f x := by
  simp [linearize, smul_eq_mul]

lemma lin_eval (x : K) (v : KnotSpace K) [DecidableEq K] :
    linearize (Pi.single x (1 : ℝ)) v = v x := by
  simp [linearize]

lemma mem_type {n : ℕ} {f : K → ℝ} :
    f ∈ ofType R n ↔ ∀ v ∈ R n, linearize f v = 0 :=
  Submodule.mem_dualAnnihilator _

lemma mono_type (h : Antitone R) {i j : ℕ} (hij : i ≤ j) :
    ofType R i ≤ ofType R j := by
  intro f hf
  exact mem_type.mpr fun v hv => mem_type.mp hf v (h hij hv)

lemma ker_member {v : KnotSpace K} (h : completionMap R v = 0) (n : ℕ) :
    v ∈ R n := by
  have hh := congrFun h n
  change (R n).mkQ v = 0 at hh
  exact (Submodule.Quotient.mk_eq_zero _).mp hh

lemma interpolate (hm : Antitone R) (ho : (1 : K → ℝ) ∈ ofType R 0)
    (hp : ∀ {m n : ℕ} {f g : K → ℝ}, f ∈ ofType R m →
      g ∈ ofType R n → f * g ∈ ofType R (m+n))
    (hs : SeparatesKnots R) (f : K → ℝ) (s : Finset K) :
    ∃ n g, g ∈ ofType R n ∧ ∀ x ∈ s, g x = f x := by
  classical
  have sep : ∀ (x : K) (t : Finset K), x ∉ t →
      ∃ (n : ℕ) (a : K → ℝ), a ∈ ofType R n ∧ a x = 1 ∧ ∀ y ∈ t, a y = 0 := by
    intro x t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, 1, ho, rfl, by simp⟩
    | @insert y t hy ih =>
      intro hx
      have hxy : x ≠ y := fun h => hx (h ▸ Finset.mem_insert_self y t)
      obtain ⟨m,a,ha,hax,hat⟩ := ih (fun h => hx (Finset.mem_insert_of_mem h))
      obtain ⟨n,b,hb,hne⟩ := hs x y hxy
      let c := (b x - b y)⁻¹ • (b - b y • (1 : K → ℝ))
      have hc : c ∈ ofType R n :=
        (ofType R n).smul_mem _ ((ofType R n).sub_mem hb
          ((ofType R n).smul_mem _ (mono_type hm (Nat.zero_le n) ho)))
      have hcx : c x = 1 := by
        simp [c, sub_ne_zero.mpr hne, smul_eq_mul]
      have hcy : c y = 0 := by simp [c, smul_eq_mul]
      refine ⟨m+n, a*c, hp ha hc, by simp [hax,hcx], ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [hcy]
      · simp [hat z hz]
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,(ofType R 0).zero_mem,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨m,g,hg,hgs⟩ := ih
    obtain ⟨n,a,ha,hax,has⟩ := sep x s hx
    refine ⟨max m n, g + (f x - g x) • a, (ofType R (max m n)).add_mem
      (mono_type hm (le_max_left _ _) hg)
      ((ofType R (max m n)).smul_mem _ (mono_type hm (le_max_right _ _) ha)), ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp [hax, smul_eq_mul]
    · simp [hgs y hy, has y hy]

lemma graded (e : ℕ → K) (he : Function.Surjective e)
    (hm : Antitone R) (ho : (1 : K → ℝ) ∈ ofType R 0)
    (hp : ∀ {m n : ℕ} {f g : K → ℝ}, f ∈ ofType R m →
      g ∈ ofType R n → f * g ∈ ofType R (m+n))
    (hs : SeparatesKnots R) : GradedLimit R := by
  classical
  intro f
  let P (n j : ℕ) := ∃ g, g ∈ ofType R n ∧ ∀ i < j, g (e i) = f (e i)
  have hP : ∀ j, ∃ n, P n j := by
    intro j
    obtain ⟨n,g,hg,h⟩ := interpolate hm ho hp hs f ((Finset.range j).image e)
    exact ⟨n,g,hg,fun i hi => h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))⟩
  let A (n : ℕ) := (Finset.range (n+1)).filter (P n)
  have hA (n : ℕ) : (A n).Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), 0, (ofType R n).zero_mem, by simp⟩⟩
  let j (n : ℕ) := (A n).max' (hA n)
  have hj (n : ℕ) : P n (j n) := (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
  choose u hu hmatch using hj
  refine ⟨u, hu, ?_⟩
  intro x
  obtain ⟨i,rfl⟩ := he x
  obtain ⟨m,g,hg,hgmatch⟩ := hP (i+1)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (max m (i+1))] with n hn
  have hmem : i+1 ∈ A n := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),g,mono_type hm (by omega : m ≤ n) hg,hgmatch⟩
  have hle : i+1 ≤ j n := Finset.le_max' _ _ hmem
  exact (hmatch n i (by omega)).symm

lemma finite_inj (h : FiniteTypeLimit R) : Function.Injective (completionMap R) := by
  classical
  intro a b hab
  have hh : completionMap R (a-b) = 0 := by
    rw [map_sub, hab]
    funext n
    change (R n).mkQ b - (R n).mkQ b = (0 : KnotSpace K ⧸ R n)
    exact sub_self _
  ext x
  obtain ⟨u,hu,ht⟩ := h (Pi.single x (1 : ℝ))
  have hz (n : ℕ) : linearize (u n) (a-b) = 0 := by
    obtain ⟨m,hm⟩ := hu n
    exact mem_type.mp hm _ (ker_member hh m)
  have hlim : Tendsto (fun n => linearize (u n) (a-b)) atTop
      (𝓝 (linearize (Pi.single x (1 : ℝ)) (a-b))) := by
    simp only [linearize, Finsupp.bilinearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum]
    exact tendsto_finsetSum _ fun y _ => tendsto_const_nhds.smul (ht y)
  have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hz n).symm)
  rw [lin_eval] at hzero
  simpa [sub_eq_zero] using hzero

end OMA.P_mo_471676

open OMA.P_mo_471676

theorem OMA.solution : type_of% @OMA.S_mo_471676.main := by
  classical
  intro K e he R hm ho hp
  have isep : Function.Injective (completionMap R) → SeparatesKnots R := by
    intro hi x y hxy
    let v : KnotSpace K := Finsupp.single x 1 - Finsupp.single y 1
    have hv : v ≠ 0 := by
      intro h
      have hh := congrArg (fun w : KnotSpace K => w x) h
      simp [v, hxy, Ne.symm hxy] at hh
    have hne : ∃ n, v ∉ R n := by
      by_contra! h
      apply hv
      apply hi
      ext n
      change (R n).mkQ v = (R n).mkQ 0
      rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h n
    obtain ⟨n,hn⟩ := hne
    obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    let f : K → ℝ := fun x => l (Finsupp.single x 1)
    have hf : linearize f = l := by
      apply Finsupp.lhom_ext
      intro z c
      rw [lin_single]
      have eq : Finsupp.single z c = c • (Finsupp.single z 1 : KnotSpace K) := by simp
      rw [eq, map_smul]
      rfl
    refine ⟨n,f,mem_type.mpr fun w hw => by rw [hf]; exact hker hw, ?_⟩
    intro h
    apply hl
    simp [v, ← hf, lin_single, h]
  have fact : Function.Injective (completionMap R) ↔ Factorization R := by
    constructor
    · intro hi f
      letI : ∀ n : ℕ, Module ℝ (KnotSpace K ⧸ R n) := fun n => Submodule.Quotient.module (R n)
      letI : Module ℝ (QuotientCoordinates R) := Pi.module ℕ (fun n => KnotSpace K ⧸ R n) ℝ
      obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (K := ℝ)
        (V := KnotSpace K) (V' := ∀ n : ℕ, KnotSpace K ⧸ R n) (completionMap R)
        (LinearMap.ker_eq_bot_of_injective (f := completionMap R) hi)
      exact ⟨(linearize f).comp g, by rw [LinearMap.comp_assoc,hg,LinearMap.comp_id]⟩
    · intro h a b hab
      ext x
      obtain ⟨g,hg⟩ := h (Pi.single x (1 : ℝ))
      have hh : linearize (Pi.single x (1 : ℝ)) a = linearize (Pi.single x (1 : ℝ)) b := by
        rw [← hg]
        exact congrArg g hab
      simpa only [lin_eval] using hh
  have gf : GradedLimit R → FiniteTypeLimit R := by
    intro h f
    obtain ⟨u,hu,ht⟩ := h f
    exact ⟨u,fun j => ⟨j,hu j⟩,ht⟩
  have sg : SeparatesKnots R → GradedLimit R := graded e he hm ho hp
  have gs : GradedLimit R → SeriesExpansion R := by
    intro h f
    obtain ⟨u,hu,ht⟩ := h f
    let v : ℕ → K → ℝ := fun n => match n with
      | 0 => u 0
      | n+1 => u (n+1) - u n
    have hv (n : ℕ) : v n ∈ ofType R n := by
      cases n with
      | zero => exact hu 0
      | succ n => exact (ofType R (n+1)).sub_mem (hu _) (mono_type hm (Nat.le_succ n) (hu n))
    refine ⟨v,hv,fun x => (ht x).congr ?_⟩
    intro n
    induction n with
    | zero => simp [v]
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [v]
  have ss : SeriesExpansion R → GradedLimit R := by
    intro h f
    obtain ⟨u,hu,ht⟩ := h f
    refine ⟨fun n => ∑ i ∈ Finset.range (n+1), u i, ?_, ?_⟩
    · intro n
      exact (ofType R n).sum_mem fun i hi => mono_type hm (by simpa using Finset.mem_range.mp hi) (hu i)
    · intro x
      simpa only [Finset.sum_apply] using ht x
  exact ⟨⟨isep, fun h => finite_inj (gf (sg h))⟩, fact,
    ⟨fun h => gs (sg (isep h)), fun h => finite_inj (gf (ss h))⟩,
    ⟨fun h => sg (isep h), fun h => finite_inj (gf h)⟩,
    ⟨fun h => gf (sg (isep h)), finite_inj⟩⟩
