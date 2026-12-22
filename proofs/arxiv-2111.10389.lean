import OMAStatements.S_arxiv_2111_10389

open OMA.S_arxiv_2111_10389

namespace OMA

abbrev EigenFiber {R : Type*} [CommRing R] (T b : R) :=
  {v : R × R // b * v.2 = v.1 * (T - v.1)}

lemma eigen_diag {R : Type*} [CommRing R] (D : R)
    (g : Matrix (Fin 2) (Fin 2) R) (hd : g.det = D) (hz : (g - 1).det = 0) :
    g 1 1 = D - (g 0 0 - 1) := by
  rw [Matrix.det_fin_two] at hd
  simp [Matrix.det_fin_two, Matrix.sub_apply] at hz
  linear_combination hd - hz

def eigen_matrix_equiv {R : Type*} [CommRing R] (D : R) :
    {g : Matrix (Fin 2) (Fin 2) R // g.det = D ∧ (g - 1).det = 0} ≃
      (Σ b : R, EigenFiber (D - 1) b) where
  toFun g := ⟨g.val 0 1, ⟨(g.val 0 0 - 1, g.val 1 0), by
    have hz := g.property.2
    simp [Matrix.det_fin_two, Matrix.sub_apply] at hz
    rw [eigen_diag D g.val g.property.1 g.property.2] at hz
    dsimp
    linear_combination -hz⟩⟩
  invFun v := ⟨!![v.2.val.1 + 1, v.1; v.2.val.2, D - v.2.val.1], by
    have h := v.2.property
    constructor
    · simp [Matrix.det_fin_two]
      linear_combination -h
    · simp [Matrix.det_fin_two, Matrix.sub_apply]
      linear_combination -h⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eigen_diag D g.val g.property.1 g.property.2]
  right_inv v := by
    rcases v with ⟨b, ⟨⟨x, c⟩, h⟩⟩
    simp

end OMA

namespace OMA

section

variable {R K : Type*} [CommRing R] [Field K]

lemma eigen_root_injective (f : R →+* K) (hf : ∀ x, IsUnit x ↔ f x ≠ 0)
    {T x y : R} (hT : IsUnit T) (hx : ¬ IsUnit x) (hy : ¬ IsUnit y)
    (h : x * (T - x) = y * (T - y)) : x = y := by
  have hx' : f x = 0 := not_ne_iff.mp (mt (hf x).mpr hx)
  have hy' : f y = 0 := not_ne_iff.mp (mt (hf y).mpr hy)
  have hu : IsUnit (T - (x + y)) := (hf _).mpr (by
    simpa [map_sub, map_add, hx', hy'] using (hf T).mp hT)
  apply hu.mul_left_cancel
  linear_combination h

lemma eigen_root_exists [Finite R] (f : R →+* K) (hf : ∀ x, IsUnit x ↔ f x ≠ 0)
    {T z : R} (hT : IsUnit T) (hz : f z = 0) :
    ∃ x, ¬ IsUnit x ∧ x * (T - x) = z := by
  let g : {x : R // ¬ IsUnit x} → {x : R // ¬ IsUnit x} := fun x =>
    ⟨x.val * (T - x.val), by
      have hx : f x.val = 0 := not_ne_iff.mp (mt (hf _).mpr x.property)
      simp [hf, map_mul, hx]⟩
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply eigen_root_injective f hf hT x.property y.property
    exact congrArg Subtype.val he
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg ⟨z, by simp [hf, hz]⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

lemma eigen_unit_fiber {T b : R} (hb : IsUnit b) :
    Nat.card (EigenFiber T b) = Nat.card R := by
  let g : EigenFiber T b → R := fun v => v.val.1
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro x y h
    change x.val.1 = y.val.1 at h
    apply Subtype.ext
    apply Prod.ext h
    apply hb.mul_left_cancel
    rw [x.property, y.property, h]
  · intro x
    obtain ⟨u, rfl⟩ := hb
    exact ⟨⟨(x, ↑u⁻¹ * (x * (T - x))), by simp [← mul_assoc]⟩, rfl⟩

lemma eigen_nonunit_fiber [Finite R] (f : R →+* K)
    (hf : ∀ x, IsUnit x ↔ f x ≠ 0)
    {T b : R} (hT : IsUnit T) (hb : ¬ IsUnit b) :
    Nat.card (EigenFiber T b) = 2 * Nat.card R := by
  classical
  have hb' : f b = 0 := not_ne_iff.mp (mt (hf _).mpr hb)
  have ht (x : R) (hx : ¬ IsUnit x) : IsUnit (T - x) := by
    have hx' : f x = 0 := not_ne_iff.mp (mt (hf _).mpr hx)
    apply (hf _).mpr
    simpa [map_sub, hx'] using (hf T).mp hT
  have hs (x c : R) (h : b * c = x * (T - x)) (hx : IsUnit x) :
      ¬ IsUnit (T - x) := by
    intro hu
    have he := congrArg f h
    simp only [map_mul, hb', zero_mul] at he
    exact (mul_ne_zero ((hf _).mp hx) ((hf _).mp hu)) he.symm
  let g : EigenFiber T b → Bool × R := fun v =>
    (if IsUnit v.val.1 then true else false, v.val.2)
  have inj : Function.Injective g := by
    intro x y h
    have hc : x.val.2 = y.val.2 := congrArg (fun v : Bool × R => v.2) h
    have he : x.val.1 * (T - x.val.1) = y.val.1 * (T - y.val.1) := by
      rw [← x.property, ← y.property, hc]
    have hflag := congrArg Prod.fst h
    change (if IsUnit x.val.1 then true else false) =
      (if IsUnit y.val.1 then true else false) at hflag
    apply Subtype.ext
    refine Prod.ext ?_ hc
    by_cases hx : IsUnit x.val.1 <;> by_cases hy : IsUnit y.val.1
    · have hxy : T - x.val.1 = T - y.val.1 := by
        apply eigen_root_injective f hf hT
          (hs _ _ x.property hx) (hs _ _ y.property hy)
        linear_combination he
      linear_combination -hxy
    · simp [hx, hy] at hflag
    · simp [hx, hy] at hflag
    · exact eigen_root_injective f hf hT hx hy he
  have surj : Function.Surjective g := by
    rintro ⟨s, c⟩
    obtain ⟨x, hx, he⟩ := eigen_root_exists f hf hT (z := b * c) (by simp [hb'])
    cases s
    · refine ⟨⟨(x, c), he.symm⟩, ?_⟩
      simp [g, hx]
    · refine ⟨⟨(T - x, c), ?_⟩, ?_⟩
      · dsimp
        linear_combination -he
      · simp [g, ht x hx]
  rw [Nat.card_congr (Equiv.ofBijective g ⟨inj, surj⟩), Nat.card_prod]
  simp

end

end OMA

namespace OMA

lemma eigen_zmod_units (p k : ℕ) (hp : p.Prime) [Fact p.Prime] [NeZero (p ^ k)]
    (hdiv : p ∣ p ^ k) (x : ZMod (p ^ k)) :
    IsUnit x ↔ ZMod.castHom hdiv (ZMod p) x ≠ 0 := by
  let f := ZMod.castHom hdiv (ZMod p)
  change IsUnit x ↔ f x ≠ 0
  constructor
  · intro h
    exact (h.map f).ne_zero
  · intro h
    have hv : (x.val : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
    have hn : (x.val : ZMod p) ≠ 0 := by
      rw [← map_natCast f, hv]
      exact h
    have hnd : ¬ p ∣ x.val := mt (ZMod.natCast_eq_zero_iff _ _).mpr hn
    rw [← hv, ZMod.isUnit_iff_coprime]
    exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right k

end OMA

namespace OMA

lemma eigen_sum {R : Type*} [Fintype R] (P : R → Prop) [DecidablePred P] (n : ℕ) :
    (∑ x : R, if P x then n else 0) = Fintype.card {x : R // P x} * n := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  simp

lemma eigen_units_card {R : Type*} [CommRing R] :
    Nat.card {x : R // IsUnit x} = Nat.card Rˣ := by
  let f : Rˣ → {x : R // IsUnit x} := fun u => ⟨u, u.isUnit⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro u v h
    exact Units.ext (congrArg Subtype.val h)
  · rintro ⟨x, ⟨u, rfl⟩⟩
    exact ⟨u, rfl⟩

lemma eigen_count {R K : Type*} [CommRing R] [Field K] [Fintype R]
    (f : R →+* K) (hf : ∀ x, IsUnit x ↔ f x ≠ 0) {T : R} (hT : IsUnit T) :
    Nat.card (Σ b : R, EigenFiber T b) =
      Nat.card R * (Nat.card R + Nat.card {x : R // ¬ IsUnit x}) := by
  classical
  have hc (b : R) : Fintype.card (EigenFiber T b) =
      Fintype.card R + (if ¬ IsUnit b then Fintype.card R else 0) := by
    by_cases h : IsUnit b
    · simpa [h, Nat.card_eq_fintype_card] using eigen_unit_fiber (T := T) h
    · simpa [h, Nat.card_eq_fintype_card, two_mul] using eigen_nonunit_fiber f hf hT h
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [hc]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eigen_sum]
  simp only [Nat.cast_id]
  ring

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10389.main := by
  classical
  intro p hp k hk D _ hD
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpow : p ^ k = p ^ (k - 1) * p := by
    calc
      p ^ k = p ^ (k - 1 + 1) := by rw [show k - 1 + 1 = k by omega]
      _ = _ := pow_succ _ _
  have hdiv : p ∣ p ^ k := by
    rw [hpow]
    exact dvd_mul_left p _
  have hT : IsUnit (D - 1) := by simpa only [neg_sub] using hD.neg
  have hRing : Nat.card (ZMod (p ^ k)) = p ^ k := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hUnits : Nat.card {x : ZMod (p ^ k) // IsUnit x} = p ^ (k - 1) * (p - 1) := by
    rw [OMA.eigen_units_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega)]
  have hNonunits : Nat.card {x : ZMod (p ^ k) // ¬ IsUnit x} = p ^ (k - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : ZMod (p ^ k) => IsUnit x),
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hRing, hUnits, hpow]
    rw [← Nat.mul_sub_left_distrib]
    simp [show p - (p - 1) = 1 by have := hp.pos; omega]
  rw [Nat.card_congr (OMA.eigen_matrix_equiv D),
    OMA.eigen_count (ZMod.castHom hdiv (ZMod p)) (OMA.eigen_zmod_units p k hp hdiv) hT,
    hRing, hNonunits]
  calc
    p ^ k * (p ^ k + p ^ (k - 1)) =
        p ^ k * p ^ (k - 1) * (p + 1) := by
      conv_lhs => congr; rfl; rw [hpow]
      ring
    _ = _ := by
      rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
