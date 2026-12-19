import OMAStatements.S_mo_90225

/-!
# Maximal subgroups of GL₂ modulo prime powers

We classify maximal subgroups of `GL₂(ℤ / p^k ℤ)`:
1. For every prime `p` and `k ≥ 1`, every maximal subgroup pulls back from level
   `r = min k (if p = 2 then 3 else 2)`, proved by showing each congruence step
   kernel above level `r` lies in every maximal subgroup via `p`-th powers.
2. For primes `p ≥ 5`, every maximal subgroup at level `p^2` either contains the
   level-1 congruence kernel or contains `SL₂(ℤ / p^2 ℤ)` (by `p`-th powering a
   unipotent lift, conjugating to span `sl₂(𝔽_p)`, lifting elementary transvections
   via commutators, and generating `SL₂`), hence pulls back from `GL₂(𝔽_p)` or
   from `(ℤ / p^k ℤ)ˣ` along `det`.
-/

namespace OMA.P_mo_90225

open OMA.S_mo_90225

/-! ### General subgroup correspondence and coatom helpers -/

lemma isCoatom_comap_iff {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (M : Subgroup Q) :
    IsCoatom (M.comap f) ↔ IsCoatom M := by
  constructor
  · rintro ⟨hMne, hMmax⟩
    refine ⟨?_, fun K hMK => ?_⟩
    · intro htop
      apply hMne
      ext x
      simp only [Subgroup.mem_top, iff_true, Subgroup.mem_comap]
      have hx : f x ∈ M := by rw [htop]; trivial
      exact hx
    · have hlt : M.comap f < K.comap f := by
        refine lt_of_le_of_ne (Subgroup.comap_mono hMK.le) ?_
        intro heq
        apply (not_le_of_gt hMK)
        intro y hy
        obtain ⟨x, rfl⟩ := hf y
        have hx : x ∈ K.comap f := hy
        rw [← heq] at hx
        exact hx
      have htop := hMmax (K.comap f) hlt
      ext y
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨x, rfl⟩ := hf y
      have hx : x ∈ K.comap f := by rw [htop]; trivial
      exact hx
  · rintro ⟨hMne, hMmax⟩
    refine ⟨?_, fun K hMK => ?_⟩
    · intro htop
      apply hMne
      ext y
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨x, rfl⟩ := hf y
      have hx : x ∈ M.comap f := by rw [htop]; trivial
      exact hx
    · have hle : M ≤ K.map f := by
        intro y hy
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨x, hMK.le hy, rfl⟩
      have hne : M ≠ K.map f := by
        intro heq
        apply (not_le_of_gt hMK)
        intro x hx
        have hfx : f x ∈ K.map f := ⟨x, hx, rfl⟩
        rw [← heq] at hfx
        exact hfx
      have htop := hMmax (K.map f) (lt_of_le_of_ne hle hne)
      ext x
      simp only [Subgroup.mem_top, iff_true]
      have hfx : f x ∈ K.map f := by rw [htop]; trivial
      rcases hfx with ⟨k, hk, hfk⟩
      have hker : k⁻¹ * x ∈ f.ker := by
        simp [MonoidHom.mem_ker, map_mul, map_inv, hfk]
      have hkerK : f.ker ≤ K := le_trans (fun z hz => by
        simp only [MonoidHom.mem_ker] at hz
        simp [Subgroup.mem_comap, hz]) hMK.le
      have hmul : k * (k⁻¹ * x) ∈ K := K.mul_mem hk (hkerK hker)
      simpa [mul_assoc] using hmul

lemma comap_eq_of_ker_le {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) {H : Subgroup G} (hker : f.ker ≤ H) :
    H = (H.map f).comap f := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_map]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have hdiff : y⁻¹ * x ∈ f.ker := by
      simp [MonoidHom.mem_ker, map_mul, map_inv, hyx]
    have hmul : y * (y⁻¹ * x) ∈ H := H.mul_mem hy (hker hdiff)
    simpa [mul_assoc] using hmul

lemma isCoatom_ker_le_or_sup_eq_top {G : Type*} [Group G]
    {H K : Subgroup G} (hH : IsCoatom H) :
    K ≤ H ∨ H ⊔ K = ⊤ := by
  by_cases hKH : K ≤ H
  · exact Or.inl hKH
  · right
    have hlt : H < H ⊔ K := lt_of_le_of_ne le_sup_left fun heq => hKH (heq ▸ le_sup_right)
    exact hH.2 (H ⊔ K) hlt

lemma exists_mul_eq_of_normal_sup_eq_top {G : Type*} [Group G]
    {H K : Subgroup G} (hK : K.Normal) (hsup : H ⊔ K = ⊤) (g : G) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  let S : Subgroup G :=
    { carrier := { x : G | ∃ h ∈ H, ∃ k ∈ K, h * k = x }
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro x y ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * k₁ * h₂) * k₂,
          K.mul_mem (by simpa [mul_assoc] using hK.conj_mem k₁ hk₁ h₂⁻¹) hk₂, ?_⟩
        group
      inv_mem' := by
        rintro x ⟨h, hh, k, hk, rfl⟩
        refine ⟨h⁻¹, H.inv_mem hh, h * k⁻¹ * h⁻¹, hK.conj_mem k⁻¹ (K.inv_mem hk) h, ?_⟩
        group }
  have hHS : H ≤ S := fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩
  have hKS : K ≤ S := fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩
  have htopS : (⊤ : Subgroup G) ≤ S := hsup ▸ sup_le hHS hKS
  exact htopS (Subgroup.mem_top g)

lemma sum_range_split2 {M : Type*} [AddCommMonoid M] (f : ℕ → M) {p : ℕ} (hp : 2 ≤ p) :
    ∑ m ∈ Finset.range (p + 1), f m =
      f 0 + f 1 + ∑ m ∈ Finset.range (p - 1), f (m + 2) := by
  rcases p with _ | _ | q
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    abel

/-! ### Reduction, determinant, and matrix arithmetic over `ZMod (p^k)` -/

lemma reduce_comp {p a b c : ℕ} (hab : c ≤ b) (hbc : b ≤ a) :
    (reduce p b c hab).comp (reduce p a b hbc) = reduce p a c (hab.trans hbc) := by
  ext g i j
  change (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ c)))
      ((ZMod.castHom (pow_dvd_pow p hbc) (ZMod (p ^ b))) (g.1 i j)) =
    (ZMod.castHom (pow_dvd_pow p (hab.trans hbc)) (ZMod (p ^ c))) (g.1 i j)
  have hcmp := ZMod.castHom_comp (pow_dvd_pow p hab) (pow_dvd_pow p hbc)
  exact congrArg (fun φ : ZMod (p ^ a) →+* ZMod (p ^ c) => φ (g.1 i j)) hcmp

lemma reduce_self {p k : ℕ} (h : k ≤ k) :
    reduce p k k h = MonoidHom.id (GL2 (p ^ k)) := by
  ext g i j
  change (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k))) (g.1 i j) = g.1 i j
  rw [ZMod.castHom_apply, ZMod.cast_id]

lemma castUnits_surjective {p a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hab : a ≤ b) :
    Function.Surjective
      (Units.map (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).toMonoidHom) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  intro u
  have hcop_a : (u.1.val).Coprime (p ^ a) :=
    (ZMod.isUnit_iff_coprime u.1.val (p ^ a)).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  have hcop_p : (u.1.val).Coprime p := hcop_a.coprime_dvd_right (dvd_pow_self p ha.ne')
  have hcop_b : (u.1.val).Coprime (p ^ b) := hcop_p.pow_right b
  have hu_b : IsUnit ((u.1.val : ℕ) : ZMod (p ^ b)) :=
    (ZMod.isUnit_iff_coprime u.1.val (p ^ b)).mpr hcop_b
  refine ⟨hu_b.unit, Units.ext ?_⟩
  simp

lemma isUnit_det_of_mod_p_eq_one {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    (hmod : M.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = 1) :
    IsUnit M.det := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hdet1 : φ M.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmod, Matrix.det_one]
  have hndvd : ¬ p ∣ M.det.val := by
    intro hd
    have h0 : (M.det.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M.det.val p).mpr hd
    have h1 : (M.det.val : ZMod p) = 1 := by
      rw [← ZMod.natCast_zmod_val M.det, map_natCast] at hdet1
      exact hdet1
    rw [h0] at h1
    exact zero_ne_one h1
  have hcop : M.det.val.Coprime (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime M.det.val (p ^ k)).mpr hcop

lemma reduce_surjective {p a b : ℕ} (hp : Nat.Prime p) (hb : 0 < b) (hba : b ≤ a) :
    Function.Surjective (reduce p a b hba) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  intro B
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)) :=
    Matrix.of fun i j => ((B.1 i j).val : ZMod (p ^ a))
  let φ : ZMod (p ^ a) →+* ZMod (p ^ b) := ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b))
  have hmap : A.map φ = B.1 := by
    ext i j
    change φ ((B.1 i j).val : ZMod (p ^ a)) = B.1 i j
    simp [φ]
  have hdet_b : IsUnit (φ A.det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    exact (Matrix.isUnit_iff_isUnit_det B.1).mp B.isUnit
  have hcop_b : A.det.val.Coprime (p ^ b) := by
    refine (ZMod.isUnit_iff_coprime A.det.val (p ^ b)).mp ?_
    rw [← ZMod.natCast_zmod_val A.det, map_natCast] at hdet_b
    exact hdet_b
  have hcop_p : A.det.val.Coprime p := hcop_b.coprime_dvd_right (dvd_pow_self p hb.ne')
  have hdet_a : IsUnit A.det := by
    simpa [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime A.det.val (p ^ a)).mpr (hcop_p.pow_right a)
  refine ⟨Matrix.nonsingInvUnit A hdet_a, Units.ext ?_⟩
  change A.map φ = B.1
  exact hmap

lemma det_surjective (n : ℕ) : Function.Surjective (det n) := by
  intro u
  let M : Matrix (Fin 2) (Fin 2) (ZMod n) := !![(u : ZMod n), 0; 0, 1]
  let Minv : Matrix (Fin 2) (Fin 2) (ZMod n) := !![(u⁻¹ : ZMod n), 0; 0, 1]
  have h1 : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv]
  have h2 : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv]
  refine ⟨⟨M, Minv, h1, h2⟩, Units.ext ?_⟩
  change M.det = (u : ZMod n)
  simp [M, Matrix.det_fin_two]

lemma det_comp_reduce {p a b : ℕ} (h : b ≤ a) :
    (det (p ^ b)).comp (reduce p a b h) =
      (Units.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ b))).toMonoidHom).comp (det (p ^ a)) := by
  ext g
  change (g.1.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ b)))).det =
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ b))) g.1.det
  exact (RingHom.map_det _ g.1).symm

lemma matrix_smul_pow {n : ℕ} {R : Type*} [CommRing R] (c : R) (A : Matrix (Fin n) (Fin n) R)
    (m : ℕ) : (c • A) ^ m = c ^ m • A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ,
      mul_comm c (c ^ m)]

lemma matrix_mul_natCast {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (c : ℕ) :
    M * (c : Matrix (Fin n) (Fin n) R) = (c : R) • M := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih, Nat.cast_succ, add_smul, one_smul]

lemma mat2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mat2_add {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) + !![e, f; g, h] =
      !![a + e, b + f; c + g, d + h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma mat2_sub {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) - !![e, f; g, h] =
      !![a - e, b - f; c - g, d - h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma mat2_eq {R : Type*} {a b c d a' b' c' d' : R}
    (h00 : a = a') (h01 : b = b') (h10 : c = c') (h11 : d = d') :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) = !![a', b'; c', d'] := by
  subst h00 h01 h10 h11; rfl

lemma zmod_pow_eq_zero_of_le {p k e : ℕ} (h : k ≤ e) :
    ((p ^ e : ℕ) : ZMod (p ^ k)) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

lemma matrix_ker_decomp {p a b : ℕ} (hp : Nat.Prime p) (hb : 0 < b) (hba : b ≤ a)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))}
    (hmod : M.map (ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b))) =
      N.map (ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b)))) :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)),
      M = N + (p ^ b : ZMod (p ^ a)) • A := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)) :=
    Matrix.of fun i j => (((M i j - N i j).val / p ^ b : ℕ) : ZMod (p ^ a))
  refine ⟨A, ?_⟩
  ext i j
  have hcast := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ b)) => X i j) hmod
  change ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b)) (M i j) =
      ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b)) (N i j) at hcast
  have hsub0 : ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b)) (M i j - N i j) = 0 := by
    rw [map_sub, hcast, sub_self]
  have hdvd : p ^ b ∣ (M i j - N i j).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b))),
      ZMod.natCast_zmod_val]
    exact hsub0
  have hmul_div : (p ^ b : ZMod (p ^ a)) * A i j = M i j - N i j := by
    dsimp [A]
    norm_cast
    rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hmul_div, add_sub_cancel]

/-! ### Part 1: Congruence descent from `p^k` to `p^r` -/

lemma ker_reduce_step_le_of_isCoatom {p k : ℕ} (hp : Nat.Prime p)
    (hk : (if p = 2 then 3 else 2) < k)
    {H : Subgroup (GL2 (p ^ k))} (hH : IsCoatom H) :
    (reduce p k (k - 1) (Nat.sub_le k 1)).ker ≤ H := by
  have hk3 : 3 ≤ k := by split_ifs at hk <;> omega
  have hk2_pos : 0 < k - 1 := by omega
  have h2k3 : k ≤ 2 * k - 3 := by omega
  have h2k2 : k ≤ 2 * (k - 1) := by omega
  have hp_case : (p = 2 → k ≤ 2 * (k - 2)) ∧ (3 ≤ p → k ≤ 3 * (k - 2)) := by
    constructor <;> intro h
    · subst h; simp at hk; omega
    · omega
  let K := (reduce p k (k - 1) (Nat.sub_le k 1)).ker
  by_contra hnot
  have hsup : H ⊔ K = ⊤ := (isCoatom_ker_le_or_sup_eq_top hH).resolve_left hnot
  apply hnot
  intro z hz
  have hz_mod : z.1.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).map
        (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).map
        (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
    rw [h1]
    exact congrArg Units.val hz
  obtain ⟨A, hA⟩ := matrix_ker_decomp hp hk2_pos (Nat.sub_le k 1) hz_mod
  let X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := 1 + ((p ^ (k - 2) : ZMod (p ^ k)) • A)
  have hX_mod : X.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) = 1 := by
    let ψ := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
    ext i j
    change ψ (X i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j
    have hp0 : ψ (p ^ (k - 2) : ZMod (p ^ k)) = 0 := by
      have hk2_ne : k - 2 ≠ 0 := by omega
      rw [map_pow]
      have hψp : ψ (p : ZMod (p ^ k)) = 0 := by
        rw [map_natCast, (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl]
      rw [hψp, zero_pow hk2_ne]
    simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hp0,
      zero_mul, add_zero]
    fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
  have hX_det : IsUnit X.det := isUnit_det_of_mod_p_eq_one hp (by omega) X hX_mod
  let x : GL2 (p ^ k) := Matrix.nonsingInvUnit X hX_det
  have hK_comm_pow : ∀ y ∈ K, Commute x y ∧ y ^ p = 1 := by
    intro y hy
    have hy_mod : y.1.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).map
          (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))).map
          (ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
      rw [h1]
      exact congrArg Units.val hy
    obtain ⟨B, hB⟩ := matrix_ker_decomp hp hk2_pos (Nat.sub_le k 1) hy_mod
    have hmul_zero : (p ^ (k - 2) : ZMod (p ^ k)) * (p ^ (k - 1) : ZMod (p ^ k)) = 0 := by
      have heq : (p ^ (k - 2) : ZMod (p ^ k)) * (p ^ (k - 1) : ZMod (p ^ k)) =
          ((p ^ (2 * k - 3) : ℕ) : ZMod (p ^ k)) := by
        push_cast; rw [← pow_add]; congr 1; omega
      rw [heq, zmod_pow_eq_zero_of_le h2k3]
    have hxy_comm : Commute x y := by
      apply Units.ext
      change x.1 * y.1 = y.1 * x.1
      have hx1 : x.1 = 1 + (p ^ (k - 2) : ZMod (p ^ k)) • A := rfl
      rw [hx1, hB]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (p ^ (k - 1) : ZMod (p ^ k)), hmul_zero, zero_smul, add_zero]
      abel
    refine ⟨hxy_comm, ?_⟩
    apply Units.ext
    change y.1 ^ p = 1
    rw [hB, add_comm]
    have hpow := (Commute.one_right ((p ^ (k - 1) : ZMod (p ^ k)) • B)).add_pow p
    rw [hpow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have htail : (∑ m ∈ Finset.range p,
        ((p ^ (k - 1) : ZMod (p ^ k)) • B) ^ (m + 1) *
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ^ (p - (m + 1)) *
          ((p.choose (m + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [one_pow, mul_one, matrix_mul_natCast, matrix_smul_pow, smul_smul]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [zero_add, pow_one, Nat.choose_one_right]
        have hpk : (p : ZMod (p ^ k)) * (p ^ (k - 1) : ZMod (p ^ k)) = 0 := by
          have heq : (p : ZMod (p ^ k)) * (p ^ (k - 1) : ZMod (p ^ k)) =
              ((p ^ k : ℕ) : ZMod (p ^ k)) := by
            push_cast; rw [← pow_succ']; congr 1; omega
          rw [heq, zmod_pow_eq_zero_of_le le_rfl]
        rw [hpk, zero_smul]
      · have hge2 : k ≤ (k - 1) * (m + 1) := by
          calc k ≤ 2 * (k - 1) := h2k2
            _ = (k - 1) * 2 := mul_comm _ _
            _ ≤ (k - 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        have hpk : ((p ^ (k - 1) : ZMod (p ^ k)) ^ (m + 1)) = 0 := by
          have heq : (p ^ (k - 1) : ZMod (p ^ k)) ^ (m + 1) =
              ((p ^ ((k - 1) * (m + 1)) : ℕ) : ZMod (p ^ k)) := by
            push_cast; rw [← pow_mul]
          rw [heq, zmod_pow_eq_zero_of_le hge2]
        rw [hpk, mul_zero, zero_smul]
    rw [htail, zero_add, one_pow]
  have hxp : x ^ p = z := by
    apply Units.ext
    change x.1 ^ p = z.1
    have hx1 : x.1 = 1 + (p ^ (k - 2) : ZMod (p ^ k)) • A := rfl
    rw [hx1, add_comm]
    have hpow := (Commute.one_right ((p ^ (k - 2) : ZMod (p ^ k)) • A)).add_pow p
    rw [hpow, sum_range_split2 _ hp.two_le]
    have ht0 : ((p ^ (k - 2) : ZMod (p ^ k)) • A) ^ 0 *
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ^ (p - 0) *
        ((p.choose 0 : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) = 1 := by simp
    have ht1 : ((p ^ (k - 2) : ZMod (p ^ k)) • A) ^ 1 *
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ^ (p - 1) *
        ((p.choose 1 : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
        (p ^ (k - 1) : ZMod (p ^ k)) • A := by
      rw [pow_one, one_pow, mul_one, Nat.choose_one_right, matrix_mul_natCast, smul_smul]
      have heq : (p : ZMod (p ^ k)) * (p ^ (k - 2) : ZMod (p ^ k)) =
          (p ^ (k - 1) : ZMod (p ^ k)) := by
        rw [← pow_succ']; congr 1; omega
      rw [heq]
    have htail : (∑ m ∈ Finset.range (p - 1),
        ((p ^ (k - 2) : ZMod (p ^ k)) • A) ^ (m + 2) *
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ^ (p - (m + 2)) *
          ((p.choose (m + 2) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [one_pow, mul_one, matrix_mul_natCast, matrix_smul_pow, smul_smul]
      by_cases hmp : m + 2 = p
      · have hge : k ≤ (k - 2) * (m + 2) := by
          rw [hmp]
          rcases hp.eq_two_or_odd with rfl | hp_odd
          · rw [mul_comm]; exact hp_case.1 rfl
          · have hp3 : 3 ≤ p := by omega
            calc k ≤ 3 * (k - 2) := hp_case.2 hp3
              _ ≤ p * (k - 2) := Nat.mul_le_mul_right _ hp3
              _ = (k - 2) * p := mul_comm _ _
        have hpk : ((p ^ (k - 2) : ZMod (p ^ k)) ^ (m + 2)) = 0 := by
          have heq : (p ^ (k - 2) : ZMod (p ^ k)) ^ (m + 2) =
              ((p ^ ((k - 2) * (m + 2)) : ℕ) : ZMod (p ^ k)) := by
            push_cast; rw [← pow_mul]
          rw [heq, zmod_pow_eq_zero_of_le hge]
        rw [hpk, mul_zero, zero_smul]
      · have hlt : m + 2 < p := by omega
        have hdvd : p ∣ p.choose (m + 2) := hp.dvd_choose hlt (by omega) le_rfl
        rcases hdvd with ⟨q, hq⟩
        have hge : k ≤ 1 + (k - 2) * (m + 2) := by
          calc k ≤ 2 * k - 3 := h2k3
            _ = 1 + 2 * (k - 2) := by omega
            _ = 1 + (k - 2) * 2 := by rw [mul_comm 2 (k - 2)]
            _ ≤ 1 + (k - 2) * (m + 2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
        have hzero : (p.choose (m + 2) : ZMod (p ^ k)) *
            (p ^ (k - 2) : ZMod (p ^ k)) ^ (m + 2) = 0 := by
          rw [hq]
          have heq : ((p * q : ℕ) : ZMod (p ^ k)) * (p ^ (k - 2) : ZMod (p ^ k)) ^ (m + 2) =
              (q : ZMod (p ^ k)) * ((p ^ (1 + (k - 2) * (m + 2)) : ℕ) : ZMod (p ^ k)) := by
            push_cast; rw [← pow_mul, pow_add, pow_one]; ring
          rw [heq, zmod_pow_eq_zero_of_le hge, mul_zero]
        rw [hzero, zero_smul]
    rw [ht0, ht1, htail, add_zero, ← hA]
  obtain ⟨h, hh, y, hy, hhy⟩ := exists_mul_eq_of_normal_sup_eq_top (K := K) (MonoidHom.normal_ker _) hsup x
  have hcomm := (hK_comm_pow y hy).1
  have hyp := (hK_comm_pow y hy).2
  have hh_eq : h = x * y⁻¹ := eq_mul_inv_of_mul_eq hhy
  have hz_eq : h ^ p = z := by
    rw [hh_eq, (hcomm.inv_right).mul_pow, inv_pow, hyp, inv_one, mul_one, hxp]
  rw [← hz_eq]
  exact H.pow_mem hh p

lemma exists_comap_of_eq {p a b : ℕ} (h : b ≤ a) (heq : a = b) (H : Subgroup (GL2 (p ^ a)))
    (hH : IsCoatom H) :
    ∃ M : Subgroup (GL2 (p ^ b)), IsCoatom M ∧ H = M.comap (reduce p a b h) := by
  subst heq
  exact ⟨H, hH, by rw [reduce_self]; rfl⟩

lemma transfer_comap {p k r₁ r₂ : ℕ} (hr : r₁ = r₂) (h₁ : r₁ ≤ k) (h₂ : r₂ ≤ k)
    (H : Subgroup (GL2 (p ^ k))) (M : Subgroup (GL2 (p ^ r₁)))
    (hM : IsCoatom M) (hHM : H = M.comap (reduce p k r₁ h₁)) :
    ∃ M' : Subgroup (GL2 (p ^ r₂)), IsCoatom M' ∧ H = M'.comap (reduce p k r₂ h₂) := by
  subst hr
  exact ⟨M, hM, hHM⟩

lemma part1_forward {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    ∀ (H : Subgroup (GL2 (p ^ k))), IsCoatom H →
      ∃ M : Subgroup (GL2 (p ^ min k (if p = 2 then 3 else 2))),
        IsCoatom M ∧ H = M.comap (reduce p k (min k (if p = 2 then 3 else 2)) (Nat.min_le_left _ _)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H hH
    by_cases hle : k ≤ (if p = 2 then 3 else 2)
    · exact exists_comap_of_eq (Nat.min_le_left _ _) (min_eq_left hle).symm H hH
    · have hk_gt : (if p = 2 then 3 else 2) < k := lt_of_not_ge hle
      have hker := ker_reduce_step_le_of_isCoatom hp hk_gt hH
      let H' : Subgroup (GL2 (p ^ (k - 1))) := H.map (reduce p k (k - 1) (Nat.sub_le k 1))
      have hH_eq : H = H'.comap (reduce p k (k - 1) (Nat.sub_le k 1)) :=
        comap_eq_of_ker_le _ hker
      have hk1_pos : 0 < k - 1 := by split_ifs at hk_gt <;> omega
      have hsurj_step := reduce_surjective hp hk1_pos (Nat.sub_le k 1)
      have hH'_coat : IsCoatom H' := (isCoatom_comap_iff _ hsurj_step H').mp (hH_eq ▸ hH)
      obtain ⟨M, hM_coat, hM_eq⟩ := ih (k - 1) (by omega) hk1_pos H' hH'_coat
      have hcomp_eq : H = M.comap (reduce p k (min (k - 1) (if p = 2 then 3 else 2))
          ((Nat.min_le_left _ _).trans (Nat.sub_le k 1))) := by
        rw [hH_eq, hM_eq, Subgroup.comap_comap, reduce_comp]
      have hmin_eq : min (k - 1) (if p = 2 then 3 else 2) = min k (if p = 2 then 3 else 2) := by
        omega
      exact transfer_comap hmin_eq ((Nat.min_le_left _ _).trans (Nat.sub_le k 1))
        (Nat.min_le_left _ _) H M hM_coat hcomp_eq

/-! ### Part 2: Serre's lemma at level `p^2` for `p ≥ 5` -/

def e12 (p : ℕ) (t : ZMod (p ^ 2)) : GL2 (p ^ 2) :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def e21 (p : ℕ) (t : ZMod (p ^ 2)) : GL2 (p ^ 2) :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def k1Elem (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) : GL2 (p ^ 2) :=
  ⟨1 + (p : ZMod (p ^ 2)) • A, 1 - (p : ZMod (p ^ 2)) • A,
    by
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have heq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
          rw [← pow_two]; norm_cast
        rw [heq, zmod_pow_eq_zero_of_le le_rfl]
      simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hp2, zero_smul]
      abel,
    by
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have heq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
          rw [← pow_two]; norm_cast
        rw [heq, zmod_pow_eq_zero_of_le le_rfl]
      simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hp2, zero_smul]
      abel⟩

lemma k1Elem_mul (p : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :
    k1Elem p A * k1Elem p B = k1Elem p (A + B) := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have heq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      rw [← pow_two]; norm_cast
    rw [heq, zmod_pow_eq_zero_of_le le_rfl]
  apply Units.ext
  change (1 + (p : ZMod (p ^ 2)) • A) * (1 + (p : ZMod (p ^ 2)) • B) =
    1 + (p : ZMod (p ^ 2)) • (A + B)
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hp2, zero_smul, add_zero, smul_add, add_assoc]

lemma k1Elem_inv (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :
    (k1Elem p A)⁻¹ = k1Elem p (-A) := by
  symm
  rw [eq_inv_iff_mul_eq_one, k1Elem_mul, neg_add_cancel]
  apply Units.ext
  change 1 + (p : ZMod (p ^ 2)) • (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) = 1
  simp

lemma k1Elem_pow (p : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) (n : ℕ) :
    k1Elem p A ^ n = k1Elem p ((n : ZMod (p ^ 2)) • A) := by
  induction n with
  | zero =>
    apply Units.ext
    simp [k1Elem]
  | succ n ih =>
    rw [pow_succ (k1Elem p A) n, ih, k1Elem_mul, Nat.cast_succ, add_smul, one_smul]

lemma k1Elem_conj (p : ℕ) (g : GL2 (p ^ 2)) (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :
    g * k1Elem p A * g⁻¹ = k1Elem p (g.1 * A * g⁻¹.1) := by
  apply Units.ext
  change g.1 * (1 + (p : ZMod (p ^ 2)) • A) * g⁻¹.1 = 1 + (p : ZMod (p ^ 2)) • (g.1 * A * g⁻¹.1)
  have hgg : g.1 * g⁻¹.1 = 1 := by
    change (g * g⁻¹).1 = 1; simp
  simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, hgg]

lemma p_smul_eq_of_mod_p {p : ℕ} (hp : Nat.Prime p)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))}
    (hmod : M.map (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))) =
      N.map (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1)))) :
    (p : ZMod (p ^ 2)) • M = (p : ZMod (p ^ 2)) • N := by
  obtain ⟨C, hC⟩ := matrix_ker_decomp hp (by decide : 0 < 1) (by decide : 1 ≤ 2) hmod
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have heq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      rw [← pow_two]; norm_cast
    rw [heq, zmod_pow_eq_zero_of_le le_rfl]
  rw [hC, smul_add]
  simp [pow_one, smul_smul, hp2]

lemma e12_add (p : ℕ) (a b : ZMod (p ^ 2)) : e12 p (a + b) = e12 p a * e12 p b := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [e12, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma e21_add (p : ℕ) (a b : ZMod (p ^ 2)) : e21 p (a + b) = e21 p a * e21 p b := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [e21, Matrix.mul_apply, Fin.sum_univ_two]

lemma e12_pow (p : ℕ) (n : ℕ) : e12 p (n : ZMod (p ^ 2)) = e12 p 1 ^ n := by
  induction n with
  | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [e12]
  | succ n ih => rw [pow_succ (e12 p 1) n, ← ih, Nat.cast_succ, e12_add]

lemma e21_pow (p : ℕ) (n : ℕ) : e21 p (n : ZMod (p ^ 2)) = e21 p 1 ^ n := by
  induction n with
  | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [e21]
  | succ n ih => rw [pow_succ (e21 p 1) n, ← ih, Nat.cast_succ, e21_add]

lemma ker_det_le_closure_e12_e21 {p : ℕ} (hp : Nat.Prime p) :
    (det (p ^ 2)).ker ≤ Subgroup.closure {e12 p 1, e21 p 1} := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let C := Subgroup.closure {e12 p 1, e21 p 1}
  have he12 : ∀ t : ZMod (p ^ 2), e12 p t ∈ C := fun t => by
    have ht : (t.val : ZMod (p ^ 2)) = t := ZMod.natCast_zmod_val t
    rw [← ht, e12_pow]
    exact C.pow_mem (Subgroup.subset_closure (by simp)) t.val
  have he21 : ∀ t : ZMod (p ^ 2), e21 p t ∈ C := fun t => by
    have ht : (t.val : ZMod (p ^ 2)) = t := ZMod.natCast_zmod_val t
    rw [← ht, e21_pow]
    exact C.pow_mem (Subgroup.subset_closure (by simp)) t.val
  have step_unit_top_left : ∀ B : GL2 (p ^ 2), B ∈ (det (p ^ 2)).ker →
      IsUnit (B.1 0 0) → B ∈ C := by
    intro B hB hunit
    rcases hunit with ⟨u, hu⟩
    have hB_det : B.1.det = 1 := congrArg Units.val hB
    rw [Matrix.det_fin_two] at hB_det
    have hu_eq : B.1 0 0 = (u : ZMod (p ^ 2)) := hu.symm
    let ui : ZMod (p ^ 2) := ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))
    have hu_ui : (u : ZMod (p ^ 2)) * ui = 1 := by
      change (u : ZMod (p ^ 2)) * (u⁻¹ : (ZMod (p ^ 2))ˣ) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hui_u : ui * (u : ZMod (p ^ 2)) = 1 := by rw [mul_comm, hu_ui]
    let b01 := B.1 0 1
    let b10 := B.1 1 0
    let b11 := B.1 1 1
    let L := e21 p (-b10 * ui)
    let R := e12 p (-ui * b01)
    let W := e12 p (u : ZMod (p ^ 2)) * e21 p (-ui) * e12 p (u : ZMod (p ^ 2)) *
      (e12 p (-1) * e21 p 1 * e12 p (-1))
    have hW_mem : W ∈ C :=
      C.mul_mem (C.mul_mem (C.mul_mem (he12 _) (he21 _)) (he12 _))
        (C.mul_mem (C.mul_mem (he12 _) (he21 _)) (he12 _))
    have hWu : W.1 = !![(u : ZMod (p ^ 2)), 0; 0, ui] := by
      have hW1 : (e12 p (u : ZMod (p ^ 2)) * e21 p (-ui) * e12 p (u : ZMod (p ^ 2))).1 =
          !![0, (u : ZMod (p ^ 2)); -ui, 0] := by
        dsimp [e12, e21]
        rw [mat2_mul, mat2_mul]
        refine mat2_eq ?_ ?_ ?_ ?_
        · calc (1 * 1 + (u : ZMod (p ^ 2)) * (-ui)) * 1 +
              (1 * 0 + (u : ZMod (p ^ 2)) * 1) * 0
              = 1 - (u : ZMod (p ^ 2)) * ui := by ring
            _ = 0 := by rw [hu_ui, sub_self]
        · calc (1 * 1 + (u : ZMod (p ^ 2)) * (-ui)) * (u : ZMod (p ^ 2)) +
              (1 * 0 + (u : ZMod (p ^ 2)) * 1) * 1
              = 2 * (u : ZMod (p ^ 2)) - ((u : ZMod (p ^ 2)) * ui) * (u : ZMod (p ^ 2)) := by ring
            _ = (u : ZMod (p ^ 2)) := by rw [hu_ui]; ring
        · ring
        · calc (0 * 1 + 1 * (-ui)) * (u : ZMod (p ^ 2)) + (0 * 0 + 1 * 1) * 1
              = 1 - ui * (u : ZMod (p ^ 2)) := by ring
            _ = 0 := by rw [hui_u, sub_self]
      have hW2 : (e12 p (-1) * e21 p 1 * e12 p (-1)).1 = !![0, -1; 1, 0] := by
        dsimp [e12, e21]
        rw [mat2_mul, mat2_mul]
        exact mat2_eq (by ring) (by ring) (by ring) (by ring)
      change (e12 p (u : ZMod (p ^ 2)) * e21 p (-ui) * e12 p (u : ZMod (p ^ 2))).1 *
        (e12 p (-1) * e21 p 1 * e12 p (-1)).1 = _
      rw [hW1, hW2, mat2_mul]
      exact mat2_eq (by ring) (by ring) (by ring) (by ring)
    have hLBR : L * B * R = W := by
      apply Units.ext
      have hdet' : (u : ZMod (p ^ 2)) * b11 - b01 * b10 = 1 := by
        simpa [hu_eq, b01, b10, b11] using hB_det
      have h11 : b11 - b10 * ui * b01 = ui := by
        calc b11 - b10 * ui * b01
            = b11 * (ui * (u : ZMod (p ^ 2))) - b10 * ui * b01 := by rw [hui_u, mul_one]
          _ = ui * ((u : ZMod (p ^ 2)) * b11 - b01 * b10) := by ring
          _ = ui * 1 := by rw [hdet']
          _ = ui := mul_one _
      have hB_mat : B.1 = !![(u : ZMod (p ^ 2)), b01; b10, b11] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hu_eq, b01, b10, b11]
      change L.1 * B.1 * R.1 = W.1
      rw [hWu, hB_mat]
      dsimp [L, R, e12, e21]
      rw [mat2_mul, mat2_mul]
      refine mat2_eq (by ring) ?_ ?_ ?_
      · calc (1 * (u : ZMod (p ^ 2)) + 0 * b10) * (-ui * b01) +
            (1 * b01 + 0 * b11) * 1
            = -(((u : ZMod (p ^ 2)) * ui) * b01) + b01 := by ring
          _ = 0 := by rw [hu_ui]; ring
      · calc (-b10 * ui * (u : ZMod (p ^ 2)) + 1 * b10) * 1 +
            (-b10 * ui * b01 + 1 * b11) * 0
            = -(b10 * (ui * (u : ZMod (p ^ 2)))) + b10 := by ring
          _ = 0 := by rw [hui_u]; ring
      · calc (-b10 * ui * (u : ZMod (p ^ 2)) + 1 * b10) * (-ui * b01) +
            (-b10 * ui * b01 + 1 * b11) * 1
            = (-(b10 * (ui * (u : ZMod (p ^ 2)))) + b10) * (-ui * b01) +
                (b11 - b10 * ui * b01) := by ring
          _ = ui := by rw [hui_u, h11]; ring
    have hB_eq : B = L⁻¹ * W * R⁻¹ := by
      rw [← hLBR]; group
    rw [hB_eq]
    exact C.mul_mem (C.mul_mem (C.inv_mem (he21 _)) hW_mem) (C.inv_mem (he12 _))
  intro A hA
  by_cases ha0 : IsUnit (A.1 0 0)
  · exact step_unit_top_left A hA ha0
  · have hA_det : A.1.det = 1 := congrArg Units.val hA
    rw [Matrix.det_fin_two] at hA_det
    have hp_dvd00 : p ∣ (A.1 0 0).val := by
      by_contra hndvd
      apply ha0
      have hcop : (A.1 0 0).val.Coprime (p ^ 2) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (A.1 0 0).val (p ^ 2)).mpr hcop
    have hp_ndvd10 : ¬ p ∣ (A.1 1 0).val := by
      intro hdvd
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      let φ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      have h00_0 : φ (A.1 0 0) = 0 := by
        rw [← ZMod.natCast_zmod_val (A.1 0 0), map_natCast]
        exact (ZMod.natCast_eq_zero_iff (A.1 0 0).val p).mpr hp_dvd00
      have h10_0 : φ (A.1 1 0) = 0 := by
        rw [← ZMod.natCast_zmod_val (A.1 1 0), map_natCast]
        exact (ZMod.natCast_eq_zero_iff (A.1 1 0).val p).mpr hdvd
      have hφ_det : φ (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) = 1 := by
        rw [hA_det, map_one]
      rw [map_sub, map_mul, map_mul, h00_0, h10_0, zero_mul, mul_zero, sub_self] at hφ_det
      exact zero_ne_one hφ_det
    let B := e12 p 1 * A
    have hB_ker : B ∈ (det (p ^ 2)).ker :=
      (det (p ^ 2)).ker.mul_mem (by
        simp [MonoidHom.mem_ker, det, e12, Units.ext_iff, Matrix.det_fin_two]) hA
    have hB00_eq : B.1 0 0 = A.1 0 0 + A.1 1 0 := by
      simp [B, e12, Matrix.mul_apply, Fin.sum_univ_two]
    have hB00_unit : IsUnit (B.1 0 0) := by
      have : NeZero p := ⟨hp.ne_zero⟩
      let φ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      have hndvd : ¬ p ∣ (B.1 0 0).val := by
        intro hd
        have hB0 : φ (B.1 0 0) = 0 := by
          rw [← ZMod.natCast_zmod_val (B.1 0 0), map_natCast]
          exact (ZMod.natCast_eq_zero_iff (B.1 0 0).val p).mpr hd
        have h00_0 : φ (A.1 0 0) = 0 := by
          rw [← ZMod.natCast_zmod_val (A.1 0 0), map_natCast]
          exact (ZMod.natCast_eq_zero_iff (A.1 0 0).val p).mpr hp_dvd00
        rw [hB00_eq, map_add, h00_0, zero_add] at hB0
        apply hp_ndvd10
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast φ, ZMod.natCast_zmod_val]
        exact hB0
      have hcop : (B.1 0 0).val.Coprime (p ^ 2) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (B.1 0 0).val (p ^ 2)).mpr hcop
    have hB_mem : B ∈ C := step_unit_top_left B hB_ker hB00_unit
    have hA_eq : A = (e12 p 1)⁻¹ * B := by dsimp [B]; group
    rw [hA_eq]
    exact C.mul_mem (C.inv_mem (he12 1)) hB_mem

lemma surj_mod_of_not_ker_le {p : ℕ} (hp : Nat.Prime p)
    {M₂ : Subgroup (GL2 (p ^ 2))} (hM₂ : IsCoatom M₂)
    (hnot : ¬ (reduce p 2 1 (by decide : 1 ≤ 2)).ker ≤ M₂) :
    ∀ B : GL2 (p ^ 1), ∃ m ∈ M₂, reduce p 2 1 (by decide : 1 ≤ 2) m = B := by
  let K₁ := (reduce p 2 1 (by decide : 1 ≤ 2)).ker
  have hsup : M₂ ⊔ K₁ = ⊤ := (isCoatom_ker_le_or_sup_eq_top hM₂).resolve_left hnot
  intro B
  have hsurj1 := reduce_surjective hp (by decide : 0 < 1) (by decide : 1 ≤ 2)
  obtain ⟨g, rfl⟩ := hsurj1 B
  obtain ⟨m, hm, k, hk, hmk⟩ :=
    exists_mul_eq_of_normal_sup_eq_top (K := K₁) (MonoidHom.normal_ker _) hsup g
  refine ⟨m, hm, ?_⟩
  have h1 : reduce p 2 1 (by decide : 1 ≤ 2) (m * k) =
      reduce p 2 1 (by decide : 1 ≤ 2) g := congrArg _ hmk
  rw [map_mul, (MonoidHom.mem_ker.mp hk), mul_one] at h1
  exact h1

lemma hk_E12_mem {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {M₂ : Subgroup (GL2 (p ^ 2))}
    (hsurj_mod : ∀ B : GL2 (p ^ 1), ∃ m ∈ M₂, reduce p 2 1 (by decide : 1 ≤ 2) m = B) :
    k1Elem p !![0, 1; 0, 0] ∈ M₂ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 1; 0, 0]
  let φ : ZMod (p ^ 2) →+* ZMod (p ^ 1) := ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
  let u0_bar : GL2 (p ^ 1) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  obtain ⟨u, huM, hu_mod⟩ := hsurj_mod u0_bar
  have hmod_mat : u.1.map φ = (1 + E12).map φ := by
    have h : u.1.map φ = u0_bar.1 := congrArg Units.val hu_mod
    rw [h]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u0_bar, E12, map_one, map_zero]
  obtain ⟨X, hX⟩ := matrix_ker_decomp hp (by decide : 0 < 1) (by decide : 1 ≤ 2) hmod_mat
  let N := E12 + (p : ZMod (p ^ 2)) • X
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have heq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      rw [← pow_two]; norm_cast
    rw [heq, zmod_pow_eq_zero_of_le le_rfl]
  have hE12_sq : E12 * E12 = 0 := by
    dsimp [E12]; rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hN2 : N ^ 2 = (p : ZMod (p ^ 2)) • (E12 * X + X * E12) := by
    calc N ^ 2 = (E12 + (p : ZMod (p ^ 2)) • X) * (E12 + (p : ZMod (p ^ 2)) • X) := pow_two N
      _ = (p : ZMod (p ^ 2)) • (E12 * X + X * E12) := by
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp2, zero_smul,
          add_zero, hE12_sq, zero_add]
        rw [smul_add, add_comm]
  have hN_pow_dvd : ∀ m : ℕ, 2 ≤ m → ∃ Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)),
      N ^ m = (p : ZMod (p ^ 2)) • Y := by
    intro m hm
    rcases Nat.exists_eq_add_of_le' hm with ⟨q, rfl⟩
    induction q with
    | zero => exact ⟨E12 * X + X * E12, hN2⟩
    | succ q ih =>
      rcases ih (by omega) with ⟨Y, hY⟩
      rw [Nat.add_right_comm, pow_succ N (q + 2), hY, Matrix.smul_mul]
      exact ⟨Y * N, rfl⟩
  have hN4 : N ^ 4 = 0 := by
    have h4 : (4 : ℕ) = 2 + 2 := rfl
    rw [h4, pow_add, hN2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp2, zero_smul]
  have hup : u ^ p = k1Elem p E12 := by
    apply Units.ext
    change u.1 ^ p = 1 + (p : ZMod (p ^ 2)) • E12
    have hu1 : u.1 = N + 1 := by rw [hX]; simp only [N, pow_one]; abel
    rw [hu1, (Commute.one_right N).add_pow p, sum_range_split2 _ hp.two_le]
    have ht0 : N ^ 0 * (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ^ (p - 0) *
        ((p.choose 0 : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) = 1 := by simp
    have ht1 : N ^ 1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ^ (p - 1) *
        ((p.choose 1 : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) • E12 := by
      rw [pow_one, one_pow, mul_one, Nat.choose_one_right, matrix_mul_natCast]
      simp [N, smul_add, smul_smul, hp2]
    have htail : (∑ m ∈ Finset.range (p - 1),
        N ^ (m + 2) * (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ^ (p - (m + 2)) *
          ((p.choose (m + 2) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [one_pow, mul_one, matrix_mul_natCast]
      by_cases hmp : m + 2 = p
      · have hnp : N ^ (m + 2) = 0 := by
          rw [hmp]
          calc N ^ p = N ^ (4 + (p - 4)) := by congr 1; omega
            _ = N ^ 4 * N ^ (p - 4) := pow_add _ _ _
            _ = 0 := by rw [hN4, zero_mul]
        rw [hnp, smul_zero]
      · have hlt : m + 2 < p := by omega
        rcases hp.dvd_choose hlt (by omega) le_rfl with ⟨q, hq⟩
        obtain ⟨Y, hY⟩ := hN_pow_dvd (m + 2) (by omega)
        rw [hY, smul_smul, hq]
        push_cast
        rw [mul_right_comm, hp2, zero_mul, zero_smul]
    rw [ht0, ht1, htail, add_zero]
  rw [← hup]
  exact M₂.pow_mem huM p

lemma hk_E21_mem {p : ℕ} (hp : Nat.Prime p)
    {M₂ : Subgroup (GL2 (p ^ 2))}
    (hsurj_mod : ∀ B : GL2 (p ^ 1), ∃ m ∈ M₂, reduce p 2 1 (by decide : 1 ≤ 2) m = B)
    (hk_E12 : k1Elem p !![0, 1; 0, 0] ∈ M₂) :
    k1Elem p !![0, 0; 1, 0] ∈ M₂ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 1; 0, 0]
  let E21 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 0; 1, 0]
  let φ : ZMod (p ^ 2) →+* ZMod (p ^ 1) := ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
  let w_bar : GL2 (p ^ 1) := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  obtain ⟨w, hwM, hw_mod⟩ := hsurj_mod w_bar
  have hw1_mod : w.1.map φ = w_bar.1 := congrArg Units.val hw_mod
  have hw_mod_inv : reduce p 2 1 (by decide : 1 ≤ 2) w⁻¹ = w_bar⁻¹ := by rw [map_inv, hw_mod]
  have hw_inv_mod : w⁻¹.1.map φ = w_bar⁻¹.1 := congrArg Units.val hw_mod_inv
  have hprod_mod : (w.1 * E12 * w⁻¹.1).map φ = (-E21).map φ := by
    rw [Matrix.map_mul, Matrix.map_mul, hw1_mod, hw_inv_mod]
    have hE12_m : E12.map φ = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12, map_one, map_zero]
    have hmE21_m : (-E21).map φ = !![0, 0; -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E21, map_neg, map_one, map_zero]
    have hw_val : w_bar.1 = !![0, 1; -1, 0] := rfl
    have hw_inv_val : w_bar⁻¹.1 = !![0, -1; 1, 0] := rfl
    rw [hE12_m, hmE21_m, hw_val, hw_inv_val, mat2_mul, mat2_mul]
    exact mat2_eq (by ring) (by ring) (by ring) (by ring)
  have hconj : w * k1Elem p E12 * w⁻¹ = k1Elem p (-E21) := by
    rw [k1Elem_conj]
    apply Units.ext
    change 1 + (p : ZMod (p ^ 2)) • (w.1 * E12 * w⁻¹.1) = 1 + (p : ZMod (p ^ 2)) • (-E21)
    rw [p_smul_eq_of_mod_p hp hprod_mod]
  have hneg : k1Elem p (-E21) ∈ M₂ := by
    rw [← hconj]
    exact M₂.mul_mem (M₂.mul_mem hwM hk_E12) (M₂.inv_mem hwM)
  rw [← k1Elem_inv] at hneg
  simpa using M₂.inv_mem hneg

lemma hk_H0_mem {p : ℕ} (hp : Nat.Prime p)
    {M₂ : Subgroup (GL2 (p ^ 2))}
    (hsurj_mod : ∀ B : GL2 (p ^ 1), ∃ m ∈ M₂, reduce p 2 1 (by decide : 1 ≤ 2) m = B)
    (hk_E12 : k1Elem p !![0, 1; 0, 0] ∈ M₂)
    (hk_E21 : k1Elem p !![0, 0; 1, 0] ∈ M₂) :
    k1Elem p !![1, 0; 0, -1] ∈ M₂ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 1; 0, 0]
  let E21 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 0; 1, 0]
  let H0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![1, 0; 0, -1]
  let φ : ZMod (p ^ 2) →+* ZMod (p ^ 1) := ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
  let u1_bar : GL2 (p ^ 1) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  obtain ⟨u1, hu1M, hu1_mod⟩ := hsurj_mod u1_bar
  have hu1_mat : u1.1.map φ = u1_bar.1 := congrArg Units.val hu1_mod
  have hu1_mod_inv : reduce p 2 1 (by decide : 1 ≤ 2) u1⁻¹ = u1_bar⁻¹ := by rw [map_inv, hu1_mod]
  have hu1_inv_mat : u1⁻¹.1.map φ = u1_bar⁻¹.1 := congrArg Units.val hu1_mod_inv
  have hprod_mod : (u1.1 * E21 * u1⁻¹.1 - E21 + E12).map φ = H0.map φ := by
    rw [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, hu1_mat, hu1_inv_mat]
    have hE12_m : E12.map φ = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12, map_one, map_zero]
    have hE21_m : E21.map φ = !![0, 0; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E21, map_one, map_zero]
    have hH0_m : H0.map φ = !![1, 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H0, map_neg, map_one, map_zero]
    have hu1_val : u1_bar.1 = !![1, 1; 0, 1] := rfl
    have hu1_inv_val : u1_bar⁻¹.1 = !![1, -1; 0, 1] := rfl
    rw [hE12_m, hE21_m, hH0_m, hu1_val, hu1_inv_val, mat2_mul, mat2_mul, mat2_sub, mat2_add]
    · exact mat2_eq (by ring) (by ring) (by ring) (by ring)
    · exact map_sub φ
    · exact map_add φ
  have hmem : (u1 * k1Elem p E21 * u1⁻¹) * (k1Elem p E21)⁻¹ * k1Elem p E12 ∈ M₂ :=
    M₂.mul_mem (M₂.mul_mem (M₂.mul_mem (M₂.mul_mem hu1M hk_E21) (M₂.inv_mem hu1M))
      (M₂.inv_mem hk_E21)) hk_E12
  have heq : (u1 * k1Elem p E21 * u1⁻¹) * (k1Elem p E21)⁻¹ * k1Elem p E12 = k1Elem p H0 := by
    rw [k1Elem_conj, k1Elem_inv, k1Elem_mul, k1Elem_mul]
    apply Units.ext
    change 1 + (p : ZMod (p ^ 2)) • (u1.1 * E21 * u1⁻¹.1 + -E21 + E12) =
      1 + (p : ZMod (p ^ 2)) • H0
    rw [← sub_eq_add_neg, p_smul_eq_of_mod_p hp hprod_mod]
  rwa [heq] at hmem

lemma ker_det_cap_k1_le {p : ℕ} (hp : Nat.Prime p) {M₂ : Subgroup (GL2 (p ^ 2))}
    (hk_E12 : k1Elem p !![0, 1; 0, 0] ∈ M₂)
    (hk_E21 : k1Elem p !![0, 0; 1, 0] ∈ M₂)
    (hk_H0 : k1Elem p !![1, 0; 0, -1] ∈ M₂) :
    ∀ s : GL2 (p ^ 2), s ∈ (det (p ^ 2)).ker →
      s ∈ (reduce p 2 1 (by decide : 1 ≤ 2)).ker → s ∈ M₂ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 1; 0, 0]
  let E21 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 0; 1, 0]
  let H0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![1, 0; 0, -1]
  intro s hs_det hs_k1
  have hs_mod : s.1.map (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map
        (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))) := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map
        (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
    rw [h1]
    exact congrArg Units.val hs_k1
  obtain ⟨A, hA⟩ := matrix_ker_decomp hp (by decide : 0 < 1) (by decide : 1 ≤ 2) hs_mod
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have heq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      rw [← pow_two]; norm_cast
    rw [heq, zmod_pow_eq_zero_of_le le_rfl]
  have hdet1 : s.1.det = 1 := congrArg Units.val hs_det
  rw [hA, pow_one, Matrix.det_fin_two] at hdet1
  have htr : (p : ZMod (p ^ 2)) * A 1 1 = -((p : ZMod (p ^ 2)) * A 0 0) := by
    have hcalc : (1 + (p : ZMod (p ^ 2)) * A 0 0) * (1 + (p : ZMod (p ^ 2)) * A 1 1) -
        ((p : ZMod (p ^ 2)) * A 0 1) * ((p : ZMod (p ^ 2)) * A 1 0) =
        1 + (p : ZMod (p ^ 2)) * A 0 0 + (p : ZMod (p ^ 2)) * A 1 1 := by
      calc (1 + (p : ZMod (p ^ 2)) * A 0 0) * (1 + (p : ZMod (p ^ 2)) * A 1 1) -
            ((p : ZMod (p ^ 2)) * A 0 1) * ((p : ZMod (p ^ 2)) * A 1 0)
          = 1 + (p : ZMod (p ^ 2)) * A 0 0 + (p : ZMod (p ^ 2)) * A 1 1 +
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
        _ = 1 + (p : ZMod (p ^ 2)) * A 0 0 + (p : ZMod (p ^ 2)) * A 1 1 := by rw [hp2, zero_mul, add_zero]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hdet1
    rw [hcalc] at hdet1
    exact eq_neg_of_add_eq_zero_left (by linear_combination hdet1)
  have hprod_mem : k1Elem p E12 ^ (A 0 1).val * k1Elem p E21 ^ (A 1 0).val *
      k1Elem p H0 ^ (A 0 0).val ∈ M₂ :=
    M₂.mul_mem (M₂.mul_mem (M₂.pow_mem hk_E12 _) (M₂.pow_mem hk_E21 _)) (M₂.pow_mem hk_H0 _)
  have hprod_eq : k1Elem p E12 ^ (A 0 1).val * k1Elem p E21 ^ (A 1 0).val *
      k1Elem p H0 ^ (A 0 0).val = s := by
    rw [k1Elem_pow, k1Elem_pow, k1Elem_pow, k1Elem_mul, k1Elem_mul]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    apply Units.ext
    rw [hA, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [k1Elem, E12, E21, H0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa [mul_neg] using htr.symm
  rwa [hprod_eq] at hprod_mem

lemma ker_det_le_of_not_ker_reduce_le {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {M₂ : Subgroup (GL2 (p ^ 2))} (hM₂ : IsCoatom M₂)
    (hnot : ¬ (reduce p 2 1 (by decide : 1 ≤ 2)).ker ≤ M₂) :
    (det (p ^ 2)).ker ≤ M₂ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  let K₁ := (reduce p 2 1 (by decide : 1 ≤ 2)).ker
  let φ : ZMod (p ^ 2) →+* ZMod (p ^ 1) := ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
  have hsurj_mod := surj_mod_of_not_ker_le hp hM₂ hnot
  have hk_E12 := hk_E12_mem hp hp5 hsurj_mod
  have hk_E21 := hk_E21_mem hp hsurj_mod hk_E12
  have hk_H0 := hk_H0_mem hp hsurj_mod hk_E12 hk_E21
  have hk_sl2 := ker_det_cap_k1_le hp hk_E12 hk_E21 hk_H0
  have h2_cop : Nat.Coprime 2 (p ^ 1) := (hp.coprime_iff_not_dvd.mpr (by
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)).symm.pow_right 1
  let inv2 : ZMod (p ^ 1) := ((2 : ZMod (p ^ 1))⁻¹)
  have h2_inv : (2 : ZMod (p ^ 1)) * inv2 = 1 := by
    have hu : IsUnit (2 : ZMod (p ^ 1)) :=
      (ZMod.isUnit_iff_coprime 2 (p ^ 1)).mpr h2_cop
    exact ZMod.mul_inv_of_unit 2 hu
  have he12_mem : e12 p 1 ∈ M₂ := by
    let d1_bar : GL2 (p ^ 1) := ⟨!![2, 0; 0, 1], !![inv2, 0; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [h2_inv],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm, h2_inv]⟩
    let u0_bar : GL2 (p ^ 1) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    obtain ⟨d₁, hd1M, hd1_mod⟩ := hsurj_mod d1_bar
    obtain ⟨u, huM, hu_mod⟩ := hsurj_mod u0_bar
    let c₁ := d₁ * u * d₁⁻¹ * u⁻¹
    have hc1M : c₁ ∈ M₂ := M₂.mul_mem (M₂.mul_mem (M₂.mul_mem hd1M huM) (M₂.inv_mem hd1M)) (M₂.inv_mem huM)
    have hc1_det : c₁ ∈ (det (p ^ 2)).ker := by
      simp [c₁, MonoidHom.mem_ker, map_mul, map_inv]
    have hc1_mod : reduce p 2 1 (by decide : 1 ≤ 2) c₁ = reduce p 2 1 (by decide : 1 ≤ 2) (e12 p 1) := by
      dsimp [c₁]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hd1_mod, hu_mod]
      apply Units.ext
      change d1_bar.1 * u0_bar.1 * d1_bar⁻¹.1 * u0_bar⁻¹.1 = (e12 p 1).1.map φ
      have he12_m : (e12 p 1).1.map φ = !![1, 1; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e12, map_one, map_zero]
      have hd1_val : d1_bar.1 = !![2, 0; 0, 1] := rfl
      have hd1_inv_val : d1_bar⁻¹.1 = !![inv2, 0; 0, 1] := rfl
      have hu0_val : u0_bar.1 = !![1, 1; 0, 1] := rfl
      have hu0_inv_val : u0_bar⁻¹.1 = !![1, -1; 0, 1] := rfl
      rw [he12_m, hd1_val, hd1_inv_val, hu0_val, hu0_inv_val, mat2_mul, mat2_mul, mat2_mul]
      refine mat2_eq ?_ ?_ (by ring) (by ring)
      · calc ((2 * 1 + 0 * 0) * inv2 + (2 * 1 + 0 * 1) * 0) * 1 +
            ((2 * 1 + 0 * 0) * 0 + (2 * 1 + 0 * 1) * 1) * 0
            = 2 * inv2 := by ring
          _ = 1 := h2_inv
      · calc ((2 * 1 + 0 * 0) * inv2 + (2 * 1 + 0 * 1) * 0) * (-1) +
            ((2 * 1 + 0 * 0) * 0 + (2 * 1 + 0 * 1) * 1) * 1
            = -(2 * inv2) + 2 := by ring
          _ = 1 := by rw [h2_inv]; ring
    have he12_det : e12 p 1 * c₁⁻¹ ∈ (det (p ^ 2)).ker := by
      refine (det (p ^ 2)).ker.mul_mem ?_ ((det (p ^ 2)).ker.inv_mem hc1_det)
      simp [MonoidHom.mem_ker, det, e12, Units.ext_iff, Matrix.det_fin_two]
    have he12_k1 : e12 p 1 * c₁⁻¹ ∈ K₁ := by
      simp [K₁, MonoidHom.mem_ker, map_mul, map_inv, hc1_mod]
    have hmul : (e12 p 1 * c₁⁻¹) * c₁ ∈ M₂ := M₂.mul_mem (hk_sl2 _ he12_det he12_k1) hc1M
    simpa [mul_assoc] using hmul
  have he21_mem : e21 p 1 ∈ M₂ := by
    let d2_bar : GL2 (p ^ 1) := ⟨!![1, 0; 0, 2], !![1, 0; 0, inv2],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [h2_inv],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm, h2_inv]⟩
    let v0_bar : GL2 (p ^ 1) := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    obtain ⟨d₂, hd2M, hd2_mod⟩ := hsurj_mod d2_bar
    obtain ⟨v, hvM, hv_mod⟩ := hsurj_mod v0_bar
    let c₂ := d₂ * v * d₂⁻¹ * v⁻¹
    have hc2M : c₂ ∈ M₂ := M₂.mul_mem (M₂.mul_mem (M₂.mul_mem hd2M hvM) (M₂.inv_mem hd2M)) (M₂.inv_mem hvM)
    have hc2_det : c₂ ∈ (det (p ^ 2)).ker := by
      simp [c₂, MonoidHom.mem_ker, map_mul, map_inv]
    have hc2_mod : reduce p 2 1 (by decide : 1 ≤ 2) c₂ = reduce p 2 1 (by decide : 1 ≤ 2) (e21 p 1) := by
      dsimp [c₂]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hd2_mod, hv_mod]
      apply Units.ext
      change d2_bar.1 * v0_bar.1 * d2_bar⁻¹.1 * v0_bar⁻¹.1 = (e21 p 1).1.map φ
      have he21_m : (e21 p 1).1.map φ = !![1, 0; 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e21, map_one, map_zero]
      have hd2_val : d2_bar.1 = !![1, 0; 0, 2] := rfl
      have hd2_inv_val : d2_bar⁻¹.1 = !![1, 0; 0, inv2] := rfl
      have hv0_val : v0_bar.1 = !![1, 0; 1, 1] := rfl
      have hv0_inv_val : v0_bar⁻¹.1 = !![1, 0; -1, 1] := rfl
      rw [he21_m, hd2_val, hd2_inv_val, hv0_val, hv0_inv_val, mat2_mul, mat2_mul, mat2_mul]
      refine mat2_eq (by ring) (by ring) ?_ ?_
      · calc ((0 * 1 + 2 * 1) * 1 + (0 * 0 + 2 * 1) * 0) * 1 +
            ((0 * 1 + 2 * 1) * 0 + (0 * 0 + 2 * 1) * inv2) * (-1)
            = 2 - 2 * inv2 := by ring
          _ = 1 := by rw [h2_inv]; ring
      · calc ((0 * 1 + 2 * 1) * 1 + (0 * 0 + 2 * 1) * 0) * 0 +
            ((0 * 1 + 2 * 1) * 0 + (0 * 0 + 2 * 1) * inv2) * 1
            = 2 * inv2 := by ring
          _ = 1 := h2_inv
    have he21_det : e21 p 1 * c₂⁻¹ ∈ (det (p ^ 2)).ker := by
      refine (det (p ^ 2)).ker.mul_mem ?_ ((det (p ^ 2)).ker.inv_mem hc2_det)
      simp [MonoidHom.mem_ker, det, e21, Units.ext_iff, Matrix.det_fin_two]
    have he21_k1 : e21 p 1 * c₂⁻¹ ∈ K₁ := by
      simp [K₁, MonoidHom.mem_ker, map_mul, map_inv, hc2_mod]
    have hmul : (e21 p 1 * c₂⁻¹) * c₂ ∈ M₂ := M₂.mul_mem (hk_sl2 _ he21_det he21_k1) hc2M
    simpa [mul_assoc] using hmul
  have hcl : Subgroup.closure {e12 p 1, e21 p 1} ≤ M₂ :=
    (Subgroup.closure_le M₂).mpr (by rintro x (rfl | rfl) <;> assumption)
  exact le_trans (ker_det_le_closure_e12_e21 hp) hcl

end OMA.P_mo_90225

open OMA.P_mo_90225 OMA.S_mo_90225

theorem OMA.solution : type_of% @OMA.S_mo_90225.main := by
  refine ⟨fun p k hp hk => ?_, fun p k hp hp5 hk => ?_⟩
  · intro r H
    constructor
    · exact part1_forward hp hk H
    · rintro ⟨M, hM, rfl⟩
      have hr_pos : 0 < min k (if p = 2 then 3 else 2) := by
        split_ifs <;> omega
      exact (isCoatom_comap_iff _ (reduce_surjective hp hr_pos (Nat.min_le_left _ _)) M).mpr hM
  · intro H
    constructor
    · intro hH
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · left
        exact ⟨H, hH, by rw [reduce_self]; rfl⟩
      · have hk2' : 2 ≤ k := hk2
        obtain ⟨M₂', hM₂'_coat, hM₂'_eq⟩ := part1_forward hp hk H hH
        have hp2_ne : p ≠ 2 := by omega
        have hmin2 : min k (if p = 2 then 3 else 2) = 2 := by
          simp [hp2_ne]; omega
        obtain ⟨M₂, hM₂_coat, hM₂_eq⟩ := transfer_comap hmin2 (Nat.min_le_left _ _) hk2' H M₂' hM₂'_coat hM₂'_eq
        by_cases hker1 : (reduce p 2 1 (by decide : 1 ≤ 2)).ker ≤ M₂
        · left
          let M₁ : Subgroup (GL2 (p ^ 1)) := M₂.map (reduce p 2 1 (by decide : 1 ≤ 2))
          have hM₂_pull : M₂ = M₁.comap (reduce p 2 1 (by decide : 1 ≤ 2)) :=
            comap_eq_of_ker_le _ hker1
          have hM₁_coat : IsCoatom M₁ :=
            (isCoatom_comap_iff _ (reduce_surjective hp (by decide : 0 < 1) (by decide : 1 ≤ 2)) M₁).mp
              (hM₂_pull ▸ hM₂_coat)
          refine ⟨M₁, hM₁_coat, ?_⟩
          rw [hM₂_eq, hM₂_pull, Subgroup.comap_comap, reduce_comp]
        · right
          have hker_det := ker_det_le_of_not_ker_reduce_le hp hp5 hM₂_coat hker1
          let U₂ : Subgroup (ZMod (p ^ 2))ˣ := M₂.map (det (p ^ 2))
          have hM₂_pull : M₂ = U₂.comap (det (p ^ 2)) := comap_eq_of_ker_le _ hker_det
          have hU₂_coat : IsCoatom U₂ :=
            (isCoatom_comap_iff _ (det_surjective (p ^ 2)) U₂).mp (hM₂_pull ▸ hM₂_coat)
          let πu := Units.map (ZMod.castHom (pow_dvd_pow p hk2') (ZMod (p ^ 2))).toMonoidHom
          let U : Subgroup (ZMod (p ^ k))ˣ := U₂.comap πu
          have hU_coat : IsCoatom U :=
            (isCoatom_comap_iff πu (castUnits_surjective hp (by decide : 0 < 2) hk2') U₂).mpr hU₂_coat
          refine ⟨U, hU_coat, ?_⟩
          rw [hM₂_eq, hM₂_pull, Subgroup.comap_comap, det_comp_reduce hk2']
          rfl
    · rintro (⟨M, hM, rfl⟩ | ⟨U, hU, rfl⟩)
      · exact (isCoatom_comap_iff _ (reduce_surjective hp (by decide : 0 < 1) hk) M).mpr hM
      · exact (isCoatom_comap_iff _ (det_surjective (p ^ k)) U).mpr hU
