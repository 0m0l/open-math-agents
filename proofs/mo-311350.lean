import OMAStatements.S_mo_311350

open OMA.S_mo_311350
open MeasureTheory Set BigOperators

namespace OMA.P_mo_311350

def cube (I : Type*) (a b : ℝ) : Set (I → ℝ) :=
  Icc (fun _ => a) (fun _ => b)

lemma cube_vol {I : Type*} [Fintype I] (a b : ℝ) :
    volume (cube I a b) = ENNReal.ofReal (b-a) ^ Fintype.card I := by
  simp [cube, Real.volume_Icc_pi]

lemma slice_bound {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (S : Set (I → ℝ)) (a b : ℝ) (c : ENNReal)
    (hs : MeasurableSet S) (hb : S ⊆ cube I a b)
    (h : ∀ x : Subtype p → ℝ,
      volume {y : {j // ¬p j} → ℝ |
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) p).symm (x,y) ∈ S} ≤ c) :
    volume S ≤ ENNReal.ofReal (b-a) ^ Fintype.card (Subtype p) * c := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) p
  let T := e.symm ⁻¹' S
  have hm : MeasurableSet T := e.symm.measurable hs
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : I => ℝ) p
  rw [← (he.symm e).measure_preimage_equiv S, Measure.volume_eq_prod, Measure.prod_apply hm]
  have hle : ∀ x, volume (Prod.mk x ⁻¹' T) ≤ (cube (Subtype p) a b).indicator (fun _ => c) x := by
    intro x
    by_cases hx : x ∈ cube (Subtype p) a b
    · rw [indicator_of_mem hx]
      exact h x
    · rw [indicator_of_notMem hx]
      have hz : Prod.mk x ⁻¹' T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        apply hx
        have hh := hb (show e.symm (x,y) ∈ S from hy)
        have hh' : e (e.symm (x,y)) = (x,y) := e.apply_symm_apply _
        have h1 : ∀ j : Subtype p, e.symm (x,y) j = x j := by
          intro j
          exact congrFun (congrArg Prod.fst hh') j
        exact ⟨fun j => by rw [← h1 j]; exact hh.1 j,
          fun j => by rw [← h1 j]; exact hh.2 j⟩
      simp [hz]
  refine (lintegral_mono hle).trans_eq ?_
  rw [lintegral_indicator_const (show MeasurableSet (cube (Subtype p) a b) from isClosed_Icc.measurableSet), cube_vol, mul_comm]

lemma normalize {I : Type*} [Fintype I] (v : I → ℝ) (hv : v ≠ 0) :
    ∃ i : I, v i ≠ 0 ∧ ∀ j, |v j / v i| ≤ 1 := by
  classical
  have hn : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨j,Finset.mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  exact ⟨i, abs_pos.mp hp, fun k => by
    rw [abs_div, div_le_iff₀ hp, one_mul]
    exact hi k (Finset.mem_univ _)⟩

lemma slab {I : Type*} [Fintype I] (v : I → ℝ) (j : I) (hj : v j = 1)
    (a b d : ℝ) :
    volume (cube I a b ∩ {x | |∑ k, x k * v k| ≤ d}) ≤
      ENNReal.ofReal (b-a) ^ (Fintype.card I - 1) * ENNReal.ofReal (2*d) := by
  classical
  have hc : Fintype.card {k : I // k ≠ j} = Fintype.card I - 1 := by
    simpa using Fintype.card_subtype_compl (fun k : I => k = j)
  rw [← hc]
  apply slice_bound (fun k => k ≠ j) _ _ _ _
  · exact isClosed_Icc.measurableSet.inter (isClosed_le (by fun_prop) continuous_const).measurableSet
  · exact inter_subset_left
  · intro x
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun k => k ≠ j)
    let w : I → ℝ := fun k => if h : k ≠ j then x ⟨k,h⟩ else 0
    let t := ∑ k ∈ Finset.univ.erase j, w k * v k
    have hsub : {y | e.symm (x,y) ∈ cube I a b ∩ {x | |∑ k, x k * v k| ≤ d}} ⊆
        cube {k : I // ¬ k ≠ j} (-d-t) (d-t) := by
      intro y hy
      have hs : ∑ k, e.symm (x,y) k * v k = t + y ⟨j,not_not_intro rfl⟩ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, w,
            (Finset.mem_erase.mp hk).1]
        · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
      have hh := hy.2
      change |∑ k, e.symm (x,y) k * v k| ≤ d at hh
      rw [hs, abs_le] at hh
      have hyj : ∀ k : {k : I // ¬ k ≠ j}, y k = y ⟨j,not_not_intro rfl⟩ := by
        intro k
        congr 1
        exact Subtype.ext (not_ne_iff.mp k.property)
      exact ⟨fun k => by rw [hyj]; linarith [hh.1], fun k => by rw [hyj]; linarith [hh.2]⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [cube_vol]
    have hcard : Fintype.card {k : I // ¬ k ≠ j} = 1 := by
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun k : I => not_ne_iff : ∀ k : I, (¬ k ≠ j) ↔ k = j))).trans (Fintype.card_subtype_eq j)
    rw [hcard, pow_one]
    congr 1
    ring

def bad (n : ℕ) (i : Fin n) (a b d : ℝ) : Set (Entries n) :=
  {A | A ∈ cube (Fin n × Fin n) a b ∧
    ∃ u : Fin n → ℝ, u ∈ cube (Fin n) (-1) 1 ∧ u i = 1 ∧
      ∑ j, |∑ k, u k * A (k,j)| ≤ d}

lemma bad_meas (n : ℕ) (i : Fin n) (a b d : ℝ) : MeasurableSet (bad n i a b d) := by
  let K := (cube (Fin n × Fin n) a b ×ˢ cube (Fin n) (-1) 1) ∩
    {q : Entries n × (Fin n → ℝ) | q.2 i = 1 ∧ ∑ j, |∑ k, q.2 k * q.1 (k,j)| ≤ d}
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (f := fun q : Entries n × (Fin n → ℝ) => q.2 i) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun q : Entries n × (Fin n → ℝ) => ∑ j, |∑ k, q.2 k * q.1 (k,j)|) (by fun_prop) continuous_const))
  have h : bad n i a b d = Prod.fst '' K := by
    ext A
    simp [bad, K, and_assoc]
  rw [h]
  exact (hk.image continuous_fst).isClosed.measurableSet


def rowEquiv {n : ℕ} (i : Fin n) : Fin n ≃ {p : Fin n × Fin n // ¬ p.1 ≠ i} where
  toFun j := ⟨(i,j), not_not_intro rfl⟩
  invFun p := p.1.2
  left_inv := fun _ => rfl
  right_inv := fun p => Subtype.ext (Prod.ext (not_ne_iff.mp p.2).symm rfl)

lemma bad_vol {n : ℕ} (i : Fin n) (a b d : ℝ) :
    volume (bad n i a b d) ≤
      ENNReal.ofReal (b-a) ^ (n*n-1) * ENNReal.ofReal (2*d) := by
  classical
  let p : Fin n × Fin n → Prop := fun k => k.1 ≠ i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n => ℝ) p
  have hc : Fintype.card {k // ¬ p k} = n := by
    exact (Fintype.card_congr (rowEquiv i)).symm.trans (Fintype.card_fin n)
  have hc' : Fintype.card (Subtype p) = n*n-n := by
    have ht := Fintype.card_subtype_compl p
    rw [hc] at ht
    simp only [Fintype.card_prod, Fintype.card_fin] at ht
    have hl := Fintype.card_subtype_le p
    simp only [Fintype.card_prod, Fintype.card_fin] at hl
    have ht' : n = n*n - Fintype.card (Subtype p) := ht
    have hl' : Fintype.card (Subtype p) ≤ n*n := hl
    exact (Nat.sub_sub_self hl').symm.trans (congrArg (fun k : ℕ => n*n-k) ht').symm
  have hv := slice_bound p (bad n i a b d) a b
    (ENNReal.ofReal (b-a) ^ (n-1) * ENNReal.ofReal (2*d)) (bad_meas n i a b d)
    (fun _ h => h.1) ?_
  · rw [hc', ← mul_assoc, ← pow_add] at hv
    have hn : 0 < n := i.pos
    have hnn : n ≤ n*n := Nat.le_mul_of_pos_right n hn
    have hh : n*n-n+(n-1) = n*n-1 := by omega
    rwa [hh] at hv
  · intro x
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j => if h : k ≠ i then x ⟨(k,j),h⟩ else 0
    have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp [M])
    obtain ⟨v,hv0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨j,hj,hnorm⟩ := normalize v hv0
    let w : Fin n → ℝ := fun k => v k / v j
    have hwj : w j = 1 := div_self hj
    have hw : ∀ k, ∑ l, M k l * w l = 0 := by
      intro k
      have hh := congrFun hv k
      change ∑ l, M k l * v l = 0 at hh
      simp only [w, ← mul_div_assoc, ← Finset.sum_div, hh, zero_div]
    let w' : {k // ¬ p k} → ℝ := fun k => w k.1.2
    have hb : {y | e.symm (x,y) ∈ bad n i a b d} ⊆
        cube {k // ¬ p k} a b ∩ {y | |∑ k, y k * w' k| ≤ d} := by
      intro y hy
      obtain ⟨hbox,u,hu,hui,hs⟩ := hy
      have hyid : ∀ l, e.symm (x,y) (i,l) = y (rowEquiv i l) := by
        intro l
        simp [e, p, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, rowEquiv]
      have hxid : ∀ k l, k ≠ i → e.symm (x,y) (k,l) = M k l := by
        intro k l hk
        simp [e, p, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, M, hk]
      refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
      · have h := hbox.1 k.1
        have heq := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,y))) k
        change e.symm (x,y) k.1 = y k at heq
        rw [heq] at h
        exact h
      · have h := hbox.2 k.1
        have heq := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,y))) k
        change e.symm (x,y) k.1 = y k at heq
        rw [heq] at h
        exact h
      · change |∑ k, y k * w' k| ≤ d
        have heq : ∑ k, y k * w' k = ∑ l, e.symm (x,y) (i,l) * w l := by
          rw [← (rowEquiv i).sum_comp (fun k => y k * w' k)]
          simp [w', rowEquiv, hyid]
        rw [heq]
        have ht : ∑ l, e.symm (x,y) (i,l) * w l =
            ∑ l, (∑ k, u k * e.symm (x,y) (k,l)) * w l := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          have hs' : (∑ k, u k * ∑ l, e.symm (x,y) (k,l) * w l) =
              u i * ∑ l, e.symm (x,y) (i,l) * w l := by
            apply Finset.sum_eq_single i
            · intro k _ hk
              simp_rw [hxid k _ hk, hw, mul_zero]
            · simp
          rw [hs', hui, one_mul]
        rw [ht]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans hs)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hnorm l)
    refine (measure_mono hb).trans ?_
    simpa only [hc] using slab w' (rowEquiv i j) hwj a b d

lemma close_sum {n : ℕ} {A B : Entries n} {ε : ℝ}
    (h : Real.sqrt (∑ p, (A p - B p)^2) < ε) :
    ∑ p, |A p - B p| ≤ n * ε := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Fin n × Fin n => |A p - B p|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hc
  rw [← pow_two, Real.sqrt_sq (Nat.cast_nonneg n)] at hc
  exact hc.trans (by nlinarith [Real.sqrt_nonneg (∑ p, (A p - B p)^2)])

lemma tube_cover {n : ℕ} {ε a b : ℝ} (A : Entries n)
    (hA : A ∈ tube n ε) (hb : A ∈ cube (Fin n × Fin n) a b) :
    A ∈ ⋃ i : Fin n, bad n i a b (n*ε) := by
  obtain ⟨B,_,hdet,hclose⟩ := hA
  obtain ⟨v,hv0,hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨i,hi,hn⟩ := normalize v hv0
  let u : Fin n → ℝ := fun k => v k / v i
  have hu : ∀ j, ∑ k, u k * B (k,j) = 0 := by
    intro j
    have hh := congrFun hv j
    change ∑ k, v k * B (k,j) = 0 at hh
    simp only [u, div_mul_eq_mul_div, ← Finset.sum_div, hh, zero_div]
  refine mem_iUnion.mpr ⟨i,hb,u,⟨fun k => (abs_le.mp (hn k)).1, fun k => (abs_le.mp (hn k)).2⟩,
    div_self hi, ?_⟩
  calc
    ∑ j, |∑ k, u k * A (k,j)| = ∑ j, |∑ k, u k * (A (k,j)-B (k,j))| := by
      congr 1
      ext j
      simp [mul_sub, Finset.sum_sub_distrib, hu]
    _ ≤ ∑ j, ∑ k, |A (k,j)-B (k,j)| := by
      apply Finset.sum_le_sum
      intro j _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hn k)
    _ = ∑ p, |A p-B p| := by rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ n*ε := close_sum hclose

lemma tube_bound (n : ℕ) (ε a b : ℝ) (he : 0 ≤ ε) (hab : a ≤ b) :
    volume (tube n ε ∩ cube (Fin n × Fin n) a b) ≤
      ENNReal.ofReal (2*(n:ℝ)^2*ε*(b-a)^(n*n-1)) := by
  calc
    _ ≤ volume (⋃ i : Fin n, bad n i a b (n*ε)) :=
      measure_mono fun A h => tube_cover A h.1 h.2
    _ ≤ ∑ i : Fin n, volume (bad n i a b (n*ε)) := measure_iUnion_fintype_le volume _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (b-a)^(n*n-1) * ENNReal.ofReal (2*(n*ε)) :=
      Finset.sum_le_sum fun i _ => bad_vol i a b _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (sub_nonneg.mpr hab),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end OMA.P_mo_311350

open OMA.P_mo_311350

theorem OMA.solution : type_of% @OMA.S_mo_311350.main := by
  intro n ε he
  have hsub : tube n ε ⊆ cube (Fin n × Fin n) (-ε) (1+ε) := by
    intro A hA
    obtain ⟨B,hB,_,h⟩ := hA
    have hs : ∑ p, (A p - B p)^2 < ε^2 := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) h)).mp h
    have hp : ∀ p, |A p - B p| ≤ ε := by
      intro p
      have hle := Finset.single_le_sum (f := fun q => (A q - B q)^2)
        (fun q _ => sq_nonneg _) (Finset.mem_univ p)
      rw [← sq_abs (A p - B p)] at hle
      nlinarith [abs_nonneg (A p-B p)]
    exact ⟨fun p => by have := hB.1 p; have := (abs_le.mp (hp p)).1; linarith,
      fun p => by have := hB.2 p; have := (abs_le.mp (hp p)).2; linarith⟩
  constructor
  · have h := tube_bound n ε (-ε) (1+ε) he (by linarith)
    rwa [inter_eq_left.mpr hsub, show 1+ε- -ε = 1+2*ε by ring] at h
  · simpa [cube, box] using tube_bound n ε 0 1 he (by norm_num)
