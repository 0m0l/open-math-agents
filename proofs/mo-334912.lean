import OMAStatements.S_mo_334912
import Mathlib

private def sgn {r : ℕ} (S : Finset (Fin r)) (j : Fin r) : ℤ :=
  (-1 : ℤ) ^ (S.filter (· < j)).card

private lemma sgn_sq {r : ℕ} (S : Finset (Fin r)) (j : Fin r) :
    sgn S j * sgn S j = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma sgn_cancel {r : ℕ} (T : Finset (Fin r)) {a b : Fin r}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    sgn T a * sgn (T.erase a) b + sgn T b * sgn (T.erase b) a = 0 := by
  unfold sgn
  have hlt_or : a < b ∨ b < a := lt_or_gt_of_ne hab
  suffices h : ∀ {u v : Fin r}, u ∈ T → v ∈ T → u < v →
      (-1 : ℤ) ^ (T.filter (· < u)).card * (-1 : ℤ) ^ ((T.erase u).filter (· < v)).card +
      (-1 : ℤ) ^ (T.filter (· < v)).card * (-1 : ℤ) ^ ((T.erase v).filter (· < u)).card = 0 by
    rcases hlt_or with h1 | h1
    · exact h ha hb h1
    · rw [add_comm]; exact h hb ha h1
  intro u v hu hv huv
  have h1 : (T.erase u).filter (· < v) = (T.filter (· < v)).erase u := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have h2 : (T.erase v).filter (· < u) = T.filter (· < u) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt huv), hx⟩, hlt⟩
  have hu_mem : u ∈ T.filter (· < v) := Finset.mem_filter.mpr ⟨hu, huv⟩
  have hcard : (T.filter (· < v)).card = ((T.filter (· < v)).erase u).card + 1 :=
    (Finset.card_erase_add_one hu_mem).symm
  rw [h1, h2, hcard, ← pow_add, ← pow_add]
  have heq : (T.filter (· < u)).card + ((T.filter (· < v)).erase u).card =
      ((T.filter (· < v)).erase u).card + (T.filter (· < u)).card := add_comm _ _
  have hsucc : ((T.filter (· < v)).erase u).card + 1 + (T.filter (· < u)).card =
      ((T.filter (· < u)).card + ((T.filter (· < v)).erase u).card) + 1 := by omega
  rw [hsucc, pow_succ]
  ring

private lemma sgn_insert_cancel {r : ℕ} (T : Finset (Fin r)) {i j : Fin r}
    (hi : i ∉ T) (hj : j ∈ T) :
    sgn T j * sgn (insert i (T.erase j)) i + sgn (insert i T) i * sgn (insert i T) j = 0 := by
  unfold sgn
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h1 : (insert i T).filter (· < j) = insert i (T.filter (· < j)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxl⟩
        · left; rfl
        · right; exact ⟨hx, hxl⟩
      · rintro (rfl | ⟨hx, hxl⟩)
        · exact ⟨Or.inl rfl, hlt⟩
        · exact ⟨Or.inr hx, hxl⟩
    have h2 : (insert i (T.erase j)).filter (· < i) = (insert i T).filter (· < i) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hx⟩, hxl⟩
        · exact ⟨Or.inl rfl, hxl⟩
        · exact ⟨Or.inr hx, hxl⟩
      · rintro ⟨rfl | hx, hxl⟩
        · exact ⟨Or.inl rfl, hxl⟩
        · exact ⟨Or.inr ⟨ne_of_lt (lt_trans hxl hlt), hx⟩, hxl⟩
    have hni : i ∉ T.filter (· < j) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [h1, h2, Finset.card_insert_of_notMem hni, pow_succ]
    ring
  · have h1 : (insert i T).filter (· < j) = T.filter (· < j) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxl⟩
        · exact absurd (lt_trans hlt hxl) (lt_irrefl _)
        · exact ⟨hx, hxl⟩
      · rintro ⟨hx, hxl⟩; exact ⟨Or.inr hx, hxl⟩
    have h2 : (insert i T).filter (· < i) = insert j ((insert i (T.erase j)).filter (· < i)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hx, hxl⟩
        · right; exact ⟨Or.inl rfl, hxl⟩
        · by_cases hxj : x = j
          · left; exact hxj
          · right; exact ⟨Or.inr ⟨hxj, hx⟩, hxl⟩
      · rintro (rfl | ⟨rfl | ⟨_, hx⟩, hxl⟩)
        · exact ⟨Or.inr hj, hlt⟩
        · exact ⟨Or.inl rfl, hxl⟩
        · exact ⟨Or.inr hx, hxl⟩
    have hnj : j ∉ (insert i (T.erase j)).filter (· < i) := by
      intro hm
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hm).1 with h | h
      · exact hij h.symm
      · exact (Finset.mem_erase.mp h).1 rfl
    rw [h1, h2, Finset.card_insert_of_notMem hnj, pow_succ]
    ring

private lemma ideal_span_pow_eq_top {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R)
    (h : Ideal.span (Set.range f) = ⊤) (n : ℕ) :
    Ideal.span (Set.range fun i => f i ^ n) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have htop' : Ideal.span (Set.range f) ≤ m := Ideal.span_le.mpr fun _ ⟨i, hi⟩ => by
    subst hi
    exact hm.isPrime.mem_of_pow_mem n (hle (Ideal.subset_span ⟨i, rfl⟩))
  rw [h] at htop'
  exact hm.ne_top (eq_top_iff.mpr htop')

private lemma loc_mk_eq_zero_iff {R : Type*} [CommRing R] (s a : R) (n : ℕ) :
    Localization.mk a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s) = 0 ↔
      ∃ m : ℕ, s ^ m * a = 0 := by
  constructor
  · intro h
    rw [show (0 : Localization.Away s) = Localization.mk 0 1 from (Localization.mk_zero 1).symm,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
    obtain ⟨⟨c, m, hm⟩, hc⟩ := h
    dsimp at hc
    simp only [one_mul, mul_zero] at hc
    exact ⟨m, by dsimp at hm; rwa [← hm] at hc⟩
  · rintro ⟨m, hm⟩
    rw [show (0 : Localization.Away s) = Localization.mk 0 1 from (Localization.mk_zero 1).symm,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨s ^ m, m, rfl⟩, by dsimp; simp [hm]⟩

private lemma loc_mk_shift {R : Type*} [CommRing R] (s a : R) (n m : ℕ) :
    Localization.mk a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s) =
      Localization.mk (s ^ m * a) (⟨s ^ (n + m), n + m, rfl⟩ : Submonoid.powers s) := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by dsimp; rw [pow_add]; ring⟩

private lemma loc_lift_mk {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R)
    (T : Finset (Fin r)) (j : Fin r) (hj : j ∈ T) (a : R) (n : ℕ) :
    let fS : Finset (Fin r) → R := fun S => ∏ i ∈ S, f i
    let u : IsUnit (algebraMap R (Localization.Away (fS T)) (fS (T.erase j))) :=
      IsUnit.of_mul_eq_one
        (algebraMap R (Localization.Away (fS T)) (f j) *
          Localization.mk 1 (⟨fS T, Submonoid.mem_powers (fS T)⟩ : Submonoid.powers (fS T)))
        (by
          rw [← mul_assoc, ← map_mul, Finset.prod_erase_mul T f hj,
            ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
            show (1 : Localization.Away (fS T)) = Localization.mk 1 1 from Localization.mk_one.symm,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by dsimp [fS]; simp⟩)
    (IsLocalization.Away.lift (fS (T.erase j)) (g := algebraMap R (Localization.Away (fS T))) u)
      (Localization.mk a (⟨fS (T.erase j) ^ n, n, rfl⟩ : Submonoid.powers (fS (T.erase j)))) =
      Localization.mk (f j ^ n * a) (⟨fS T ^ n, n, rfl⟩ : Submonoid.powers (fS T)) := by
  dsimp only
  set fS : Finset (Fin r) → R := fun S => ∏ i ∈ S, f i
  set s := fS (T.erase j)
  set t := fS T
  set φ := IsLocalization.Away.lift (S := Localization.Away s) s (g := algebraMap R (Localization.Away t))
    (IsUnit.of_mul_eq_one
      (algebraMap R (Localization.Away t) (f j) *
        Localization.mk 1 (⟨t, Submonoid.mem_powers t⟩ : Submonoid.powers t))
      (by
        rw [← mul_assoc, ← map_mul, Finset.prod_erase_mul T f hj,
          ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
          show (1 : Localization.Away t) = Localization.mk 1 1 from Localization.mk_one.symm,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by dsimp [t, fS]; simp⟩))
  have hmul : algebraMap R (Localization.Away t) (s ^ n) *
      φ (Localization.mk a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)) =
      algebraMap R (Localization.Away t) a := by
    have h1 : φ (algebraMap R (Localization.Away s) (s ^ n)) =
        algebraMap R (Localization.Away t) (s ^ n) :=
      IsLocalization.Away.lift_eq _ _ _
    have h2 : φ (algebraMap R (Localization.Away s) a) =
        algebraMap R (Localization.Away t) a :=
      IsLocalization.Away.lift_eq _ _ _
    rw [← h1, ← map_mul, ← h2]
    congr 1
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by dsimp; ring⟩
  have hmul' : algebraMap R (Localization.Away t) (s ^ n) *
      Localization.mk (f j ^ n * a) (⟨t ^ n, n, rfl⟩ : Submonoid.powers t) =
      algebraMap R (Localization.Away t) a := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    dsimp
    have hprod : s * f j = t := Finset.prod_erase_mul T f hj
    have hpow : s ^ n * f j ^ n = t ^ n := by rw [← mul_pow, hprod]
    calc (1 : R) * (1 * (s ^ n * (f j ^ n * a)))
        = (s ^ n * f j ^ n) * a := by ring
      _ = t ^ n * a := by rw [hpow]
      _ = 1 * (1 * t ^ n * a) := by ring
  have hunit : IsUnit (algebraMap R (Localization.Away t) (s ^ n)) := by
    rw [map_pow]
    exact (IsUnit.of_mul_eq_one
      (algebraMap R (Localization.Away t) (f j) *
        Localization.mk 1 (⟨t, Submonoid.mem_powers t⟩ : Submonoid.powers t))
      (by
        rw [← mul_assoc, ← map_mul, Finset.prod_erase_mul T f hj,
          ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
          show (1 : Localization.Away t) = Localization.mk 1 1 from Localization.mk_one.symm,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by dsimp [t, fS]; simp⟩)).pow n
  exact hunit.mul_left_cancel (hmul.trans hmul'.symm)

theorem OMA.solution : type_of% @OMA.S_mo_334912.main := by
  intro R _ r f
  let Iq : ℕ → Type := fun q => {S : Finset (Fin r) // S.card = q + 1}
  let fS : Finset (Fin r) → R := fun S => ∏ i ∈ S, f i
  let P : ℕ → Type _ := fun q => Iq q → R
  let C : ℕ → Type _ := fun q => ∀ S : Iq q, Localization.Away (fS S.1)
  have hcard_erase : ∀ {q : ℕ} (T : Iq (q + 1)) (j : T.1),
      (T.1.erase j.1).card = q + 1 := fun T j => by
    rw [Finset.card_erase_of_mem j.2, T.2]; omega
  let dP : ∀ (_ : ℕ) (q : ℕ), P q →ₗ[R] P (q + 1) := fun n q =>
    { toFun := fun x T => ∑ j ∈ T.1.attach,
        sgn T.1 j.1 • (f j.1 ^ n * x ⟨T.1.erase j.1, hcard_erase T j⟩)
      map_add' := fun x y => by
        funext T
        change ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * (x ⟨T.1.erase j.1, hcard_erase T j⟩ + y ⟨T.1.erase j.1, hcard_erase T j⟩)) =
          (∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * x ⟨T.1.erase j.1, hcard_erase T j⟩)) +
          (∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * y ⟨T.1.erase j.1, hcard_erase T j⟩))
        simp only [mul_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        funext T
        change ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * (a * x ⟨T.1.erase j.1, hcard_erase T j⟩)) =
          a * ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * x ⟨T.1.erase j.1, hcard_erase T j⟩)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [zsmul_eq_mul]; ring }
  let τ : ∀ (_ : ℕ) (q : ℕ), P q →ₗ[R] P q := fun _ q =>
    { toFun := fun x S => fS S.1 * x S
      map_add' := fun x y => by funext S; exact mul_add _ _ _
      map_smul' := fun a x => by funext S; exact mul_left_comm _ _ _ }
  let res : ∀ (q : ℕ) (T : Iq (q + 1)) (j : T.1),
      Localization.Away (fS (T.1.erase j.1)) →ₐ[R] Localization.Away (fS T.1) :=
    fun _ T j =>
      { toRingHom := IsLocalization.Away.lift (S := Localization.Away (fS (T.1.erase j.1)))
          (fS (T.1.erase j.1))
          (g := algebraMap R (Localization.Away (fS T.1)))
          (IsUnit.of_mul_eq_one
            (algebraMap R (Localization.Away (fS T.1)) (f j.1) *
              Localization.mk 1 (⟨fS T.1, Submonoid.mem_powers (fS T.1)⟩ : Submonoid.powers (fS T.1)))
            (by
              rw [← mul_assoc, ← map_mul, Finset.prod_erase_mul T.1 f j.2,
                ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
                show (1 : Localization.Away (fS T.1)) = Localization.mk 1 1 from Localization.mk_one.symm,
                Localization.mk_eq_mk_iff, Localization.r_iff_exists]
              exact ⟨1, by dsimp [fS]; simp⟩))
        commutes' := fun a => IsLocalization.Away.lift_eq _ _ a }
  let dC : ∀ q, C q →ₗ[R] C (q + 1) := fun q =>
    { toFun := fun y T => ∑ j ∈ T.1.attach,
        sgn T.1 j.1 • res q T j (y ⟨T.1.erase j.1, hcard_erase T j⟩)
      map_add' := fun x y => by
        funext T
        change ∑ j ∈ T.1.attach, sgn T.1 j.1 • res q T j (x ⟨T.1.erase j.1, hcard_erase T j⟩ + y ⟨T.1.erase j.1, hcard_erase T j⟩) =
          (∑ j ∈ T.1.attach, sgn T.1 j.1 • res q T j (x ⟨T.1.erase j.1, hcard_erase T j⟩)) +
          (∑ j ∈ T.1.attach, sgn T.1 j.1 • res q T j (y ⟨T.1.erase j.1, hcard_erase T j⟩))
        simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        funext T
        change ∑ j ∈ T.1.attach, sgn T.1 j.1 • res q T j (a • x ⟨T.1.erase j.1, hcard_erase T j⟩) =
          a • ∑ j ∈ T.1.attach, sgn T.1 j.1 • res q T j (x ⟨T.1.erase j.1, hcard_erase T j⟩)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_comm] }
  let Φ : ∀ (_ : ℕ) (q : ℕ), P q →ₗ[R] C q := fun n q =>
    { toFun := fun x S => Localization.mk (x S) (⟨fS S.1 ^ n, n, rfl⟩ : Submonoid.powers (fS S.1))
      map_add' := fun x y => by
        funext S
        change Localization.mk (x S + y S) _ = Localization.mk (x S) _ + Localization.mk (y S) _
        rw [Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩; dsimp; ring
      map_smul' := fun a x => by
        funext S
        change Localization.mk (a * x S) _ = a • Localization.mk (x S) _
        rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩; dsimp; ring }
  let η : R →ₗ[R] C 0 :=
    { toFun := fun a S => algebraMap R (Localization.Away (fS S.1)) a
      map_add' := fun a b => by funext S; exact map_add _ _ _
      map_smul' := fun a b => by
        funext S
        change algebraMap R (Localization.Away (fS S.1)) (a * b) = a • algebraMap R (Localization.Away (fS S.1)) b
        rw [Algebra.smul_def, map_mul] }
  -- Helper: Φ is jointly surjective across stages n (since Iq q is finite!)
  have hΦ_surj : ∀ (q : ℕ) (y : C q), ∃ (n : ℕ) (x : P q), Φ n q x = y := by
    intro q y
    have hpt : ∀ S : Iq q, ∃ (n : ℕ) (a : R),
        Localization.mk a (⟨fS S.1 ^ n, n, rfl⟩ : Submonoid.powers (fS S.1)) = y S := by
      intro S
      refine Localization.induction_on (y S) fun ⟨a, ⟨s, n, hs⟩⟩ => ?_
      refine ⟨n, a, ?_⟩
      congr 1; exact Subtype.ext hs
    choose ns as hnas using hpt
    let N : ℕ := Finset.univ.sup ns
    refine ⟨N, fun S => fS S.1 ^ (N - ns S) * as S, ?_⟩
    funext S
    change Localization.mk (fS S.1 ^ (N - ns S) * as S) (⟨fS S.1 ^ N, N, rfl⟩ : Submonoid.powers (fS S.1)) = y S
    have hle : ns S ≤ N := Finset.le_sup (f := ns) (Finset.mem_univ S)
    have hN : N = ns S + (N - ns S) := by omega
    rw [← hnas S]
    rw [loc_mk_shift (fS S.1) (as S) (ns S) (N - ns S)]
    exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by
      dsimp; congr 2; rw [← hN]⟩)
  -- Helper: iterated τ formula
  let τpow : ∀ (_ : ℕ) (m q : ℕ), P q →ₗ[R] P q := fun _ m _ =>
    { toFun := fun x S => fS S.1 ^ m * x S
      map_add' := fun x y => by funext S; exact mul_add _ _ _
      map_smul' := fun a x => by funext S; exact mul_left_comm _ _ _ }
  have hΦ_τpow : ∀ (n m q : ℕ) (x : P q), Φ (n + m) q (τpow n m q x) = Φ n q x := fun n m q x => by
    funext S
    exact (loc_mk_shift (fS S.1) (x S) n m).symm
  have hΦ_eq_zero : ∀ (n q : ℕ) (x : P q), Φ n q x = 0 → ∃ m : ℕ, τpow n m q x = 0 := by
    intro n q x hx
    have hpt : ∀ S : Iq q, ∃ m : ℕ, fS S.1 ^ m * x S = 0 := fun S =>
      (loc_mk_eq_zero_iff (fS S.1) (x S) n).1 (congrFun hx S)
    choose ms hms using hpt
    refine ⟨Finset.univ.sup ms, ?_⟩
    funext S
    have hle : ms S ≤ Finset.univ.sup ms := Finset.le_sup (f := ms) (Finset.mem_univ S)
    change fS S.1 ^ Finset.univ.sup ms * x S = 0
    have hsplit : Finset.univ.sup ms = (Finset.univ.sup ms - ms S) + ms S := by omega
    rw [hsplit, pow_add, mul_assoc, hms S, mul_zero]
  have hdP_τpow : ∀ (n m q : ℕ) (x : P q),
      dP (n + m) q (τpow n m q x) = τpow n m (q + 1) (dP n q x) := by
    intro n m q x
    funext T
    change ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ (n + m) * (fS (T.1.erase j.1) ^ m * x ⟨T.1.erase j.1, hcard_erase T j⟩)) =
      fS T.1 ^ m * ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * x ⟨T.1.erase j.1, hcard_erase T j⟩)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zsmul_eq_mul]
    have hprod : f j.1 * fS (T.1.erase j.1) = fS T.1 := Finset.mul_prod_erase T.1 f j.2
    rw [pow_add, show f j.1 ^ n * f j.1 ^ m * (fS (T.1.erase j.1) ^ m * x _) =
        (f j.1 * fS (T.1.erase j.1)) ^ m * (f j.1 ^ n * x _) by rw [mul_pow]; ring, hprod]
    ring
  -- Key lemma: dP² = 0
  have hdP_sq : ∀ n q, dP n (q + 1) ∘ₗ dP n q = 0 := by
    intro n q
    apply LinearMap.ext; intro x
    funext U
    change ∑ a ∈ U.1.attach, sgn U.1 a.1 • (f a.1 ^ n *
      ∑ b ∈ (U.1.erase a.1).attach, sgn (U.1.erase a.1) b.1 •
        (f b.1 ^ n * x ⟨(U.1.erase a.1).erase b.1, hcard_erase ⟨U.1.erase a.1, hcard_erase U a⟩ b⟩)) = 0
    -- Rewrite double sum over ordered distinct pairs (a, b) ∈ U.1 ×ˢ U.1 with a ≠ b
    let pairSet : Finset (Fin r × Fin r) := U.1.offDiag
    have hrew : ∑ a ∈ U.1.attach, sgn U.1 a.1 • (f a.1 ^ n *
        ∑ b ∈ (U.1.erase a.1).attach, sgn (U.1.erase a.1) b.1 •
          (f b.1 ^ n * x ⟨(U.1.erase a.1).erase b.1, hcard_erase ⟨U.1.erase a.1, hcard_erase U a⟩ b⟩)) =
        ∑ p ∈ pairSet, (sgn U.1 p.1 * sgn (U.1.erase p.1) p.2) •
          (f p.1 ^ n * f p.2 ^ n *
            if hp : p.1 ∈ U.1 ∧ p.2 ∈ U.1 ∧ p.1 ≠ p.2 then
              x ⟨(U.1.erase p.1).erase p.2, by
                have h2 : p.2 ∈ U.1.erase p.1 := Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩
                rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hp.1, U.2]; omega⟩
            else 0) := by
      have hL : ∑ a ∈ U.1.attach, sgn U.1 a.1 • (f a.1 ^ n *
          ∑ b ∈ (U.1.erase a.1).attach, sgn (U.1.erase a.1) b.1 •
            (f b.1 ^ n * x ⟨(U.1.erase a.1).erase b.1, hcard_erase ⟨U.1.erase a.1, hcard_erase U a⟩ b⟩)) =
          ∑ a ∈ U.1.attach, ∑ b ∈ (U.1.erase a.1).attach,
            (sgn U.1 a.1 * sgn (U.1.erase a.1) b.1) •
              (f a.1 ^ n * f b.1 ^ n * x ⟨(U.1.erase a.1).erase b.1, hcard_erase ⟨U.1.erase a.1, hcard_erase U a⟩ b⟩) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [zsmul_eq_mul]; push_cast; ring
      rw [hL]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => (s.1.1, s.2.1)) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_offDiag]
        have hb := Finset.mem_erase.mp s.2.2
        exact ⟨s.1.2, hb.2, hb.1.symm⟩
      · intro s1 _ s2 _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        cases s1 with | mk a1 b1 =>
        cases s2 with | mk a2 b2 =>
        have ha : a1 = a2 := Subtype.ext h1
        subst ha
        have hb : b1 = b2 := Subtype.ext h2
        subst hb; rfl
      · intro p hp
        rw [Finset.mem_offDiag] at hp
        exact ⟨⟨⟨p.1, hp.1⟩, ⟨p.2, Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩⟩,
          by simp, rfl⟩
      · intro s _
        have hb := Finset.mem_erase.mp s.2.2
        have hp : s.1.1 ∈ U.1 ∧ s.2.1 ∈ U.1 ∧ s.1.1 ≠ s.2.1 := ⟨s.1.2, hb.2, hb.1.symm⟩
        simp [hp]
    rw [hrew]
    -- Involution (a, b) ↦ (b, a) cancels terms pairwise!
    let term : Fin r × Fin r → R := fun p =>
      (sgn U.1 p.1 * sgn (U.1.erase p.1) p.2) •
        (f p.1 ^ n * f p.2 ^ n *
          if hp : p.1 ∈ U.1 ∧ p.2 ∈ U.1 ∧ p.1 ≠ p.2 then
            x ⟨(U.1.erase p.1).erase p.2, by
              have h2 : p.2 ∈ U.1.erase p.1 := Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩
              rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hp.1, U.2]; omega⟩
          else 0)
    have hswap : ∑ p ∈ pairSet, term p = ∑ p ∈ pairSet, term p.swap :=
      Finset.sum_bij (fun p _ => p.swap)
        (fun p hp => by rw [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p hp => ⟨p.swap, by rw [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩, Prod.swap_swap p⟩)
        (fun _ _ => rfl)
    have hadd0 : ∀ p ∈ pairSet, term p + term p.swap = 0 := by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      have hp1 : p.1 ∈ U.1 ∧ p.2 ∈ U.1 ∧ p.1 ≠ p.2 := hp
      have hp2 : p.2 ∈ U.1 ∧ p.1 ∈ U.1 ∧ p.2 ≠ p.1 := ⟨hp.2.1, hp.1, hp.2.2.symm⟩
      dsimp only [term, Prod.swap]
      rw [dif_pos hp1, dif_pos hp2]
      have hset : (U.1.erase p.1).erase p.2 = (U.1.erase p.2).erase p.1 := Finset.erase_right_comm
      have hsub : (⟨(U.1.erase p.1).erase p.2, by
          have h2 : p.2 ∈ U.1.erase p.1 := Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩
          rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hp.1, U.2]; omega⟩ : Iq q) =
          ⟨(U.1.erase p.2).erase p.1, by
            have h2 : p.1 ∈ U.1.erase p.2 := Finset.mem_erase.mpr ⟨hp.2.2, hp.1⟩
            rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hp.2.1, U.2]; omega⟩ :=
        Subtype.ext hset
      rw [hsub, mul_comm (f p.2 ^ n) (f p.1 ^ n), ← add_smul,
        sgn_cancel U.1 hp.1 hp.2.1 hp.2.2, zero_smul]
    -- Over an arbitrary ring (2 could be a zero divisor!), partition offDiag into {p.1 < p.2} and {p.2 < p.1}!
    have hpart : pairSet = pairSet.filter (fun p => p.1 < p.2) ∪ pairSet.filter (fun p => p.2 < p.1) := by
      ext p; simp only [pairSet, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · intro hp; rcases lt_or_gt_of_ne hp.2.2 with h | h
        · left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (pairSet.filter (fun p => p.1 < p.2)) (pairSet.filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have l1 := (Finset.mem_filter.mp h1).2
      have l2 := (Finset.mem_filter.mp h2).2
      exact lt_asymm l1 l2
    change ∑ p ∈ pairSet, term p = 0
    rw [hpart, Finset.sum_union hdisj]
    have hbij : ∑ p ∈ pairSet.filter (fun p => p.2 < p.1), term p =
        ∑ p ∈ pairSet.filter (fun p => p.1 < p.2), term p.swap :=
      Finset.sum_bij (fun p _ => p.swap)
        (fun p hp => by
          simp only [pairSet, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p hp => ⟨p.swap, by
          simp only [pairSet, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩, Prod.swap_swap p⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p hp => hadd0 p (Finset.mem_filter.mp hp).1
  -- Commutativity τ ∘ dP = dP ∘ τ
  have hτ_comm : ∀ n q, τ n (q + 1) ∘ₗ dP n q = dP (n + 1) q ∘ₗ τ n q := by
    intro n q; apply LinearMap.ext; intro x; funext T
    simpa [τpow, pow_one, τ] using congrFun (hdP_τpow n 1 q x).symm T
  -- Commutativity Φ ∘ τ = Φ
  have hΦ_τ : ∀ n q, Φ (n + 1) q ∘ₗ τ n q = Φ n q := by
    intro n q; apply LinearMap.ext; intro x
    simpa [τpow, pow_one, τ] using hΦ_τpow n 1 q x
  -- Commutativity Φ ∘ dP = dC ∘ Φ
  have hΦ_d : ∀ n q, Φ n (q + 1) ∘ₗ dP n q = dC q ∘ₗ Φ n q := by
    intro n q; apply LinearMap.ext; intro x; funext T
    change Localization.mk (∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ n * x ⟨T.1.erase j.1, hcard_erase T j⟩))
        (⟨fS T.1 ^ n, n, rfl⟩ : Submonoid.powers (fS T.1)) =
      ∑ j ∈ T.1.attach, sgn T.1 j.1 • res q T j
        (Localization.mk (x ⟨T.1.erase j.1, hcard_erase T j⟩)
          (⟨fS (T.1.erase j.1) ^ n, n, rfl⟩ : Submonoid.powers (fS (T.1.erase j.1))))
    have hsum_mk : ∀ (s : Finset T.1) (g : T.1 → R),
        Localization.mk (∑ j ∈ s, g j) (⟨fS T.1 ^ n, n, rfl⟩ : Submonoid.powers (fS T.1)) =
        ∑ j ∈ s, Localization.mk (g j) (⟨fS T.1 ^ n, n, rfl⟩ : Submonoid.powers (fS T.1)) := by
      intro s g
      classical
      induction s using Finset.cons_induction with
      | empty => exact Localization.mk_zero _
      | cons a t hat ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih, Localization.add_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by dsimp; ring⟩
    rw [hsum_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hres : res q T j
        (Localization.mk (x ⟨T.1.erase j.1, hcard_erase T j⟩)
          (⟨fS (T.1.erase j.1) ^ n, n, rfl⟩ : Submonoid.powers (fS (T.1.erase j.1)))) =
        Localization.mk (f j.1 ^ n * x ⟨T.1.erase j.1, hcard_erase T j⟩)
          (⟨fS T.1 ^ n, n, rfl⟩ : Submonoid.powers (fS T.1)) :=
      loc_lift_mk f T.1 j.1 j.2 (x ⟨T.1.erase j.1, hcard_erase T j⟩) n
    rw [hres]
    simp only [zsmul_eq_mul]
    rw [← map_intCast (algebraMap R (Localization.Away (fS T.1))) (sgn T.1 j.1),
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by dsimp; ring⟩
  -- dC² = 0 follows immediately from dP² = 0 + hΦ_surj + hΦ_d!
  have hdC_sq : ∀ q, dC (q + 1) ∘ₗ dC q = 0 := by
    intro q; apply LinearMap.ext; intro y
    obtain ⟨n, x, rfl⟩ := hΦ_surj q y
    change dC (q + 1) (dC q (Φ n q x)) = 0
    have h1 := congrFun (congrArg DFunLike.coe (hΦ_d n q)) x
    have h2 := congrFun (congrArg DFunLike.coe (hΦ_d n (q + 1))) (dP n q x)
    have h3 := congrFun (congrArg DFunLike.coe (hdP_sq n q)) x
    change Φ n (q + 1) (dP n q x) = dC q (Φ n q x) at h1
    change Φ n (q + 2) (dP n (q + 1) (dP n q x)) = dC (q + 1) (Φ n (q + 1) (dP n q x)) at h2
    change dP n (q + 1) (dP n q x) = 0 at h3
    rw [← h1, ← h2, h3, map_zero]
  -- Helper: compatibility of g with τpow
  have hcompat_pow : ∀ {q : ℕ} {M : Type _} [AddCommGroup M] [Module R M]
      (g : ∀ n : ℕ, P q →ₗ[R] M), (∀ n, g (n + 1) ∘ₗ τ n q = g n) →
      ∀ (n m : ℕ) (x : P q), g (n + m) (τpow n m q x) = g n x := by
    intro q M _ _ g hg n m
    induction m with
    | zero => intro x; simp [τpow]
    | succ m ih =>
      intro x
      have hstep := congrFun (congrArg DFunLike.coe (hg (n + m))) (τpow n m q x)
      change g (n + m + 1) (τ (n + m) q (τpow n m q x)) = g (n + m) (τpow n m q x) at hstep
      have heq : τ (n + m) q (τpow n m q x) = τpow n (m + 1) q x := by
        funext S; change fS S.1 * (fS S.1 ^ m * x S) = fS S.1 ^ (m + 1) * x S
        rw [pow_succ', mul_assoc]
      rw [← Nat.add_assoc, ← heq, hstep, ih]
  refine ⟨dP, τ, res, dC, Φ, η,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, hdP_sq, hdC_sq, hτ_comm, hΦ_τ, hΦ_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Finite free + amplitude [0, r - 1]
    intro q
    refine ⟨inferInstance, inferInstance, fun hr => ?_⟩
    have hempty : IsEmpty (Iq q) := ⟨fun ⟨S, hS⟩ => by
      have hle : S.card ≤ Fintype.card (Fin r) := Finset.card_le_univ S
      simp [hS] at hle; omega⟩
    exact inferInstance
  · -- Degreewise filtered colimit universal property
    intro q M _ _ g hg
    have hwell : ∀ (n1 n2 : ℕ) (x1 x2 : P q), Φ n1 q x1 = Φ n2 q x2 → g n1 x1 = g n2 x2 := by
      intro n1 n2 x1 x2 heq
      let N := max n1 n2
      have h1 : n1 + (N - n1) = N := by omega
      have h2 : n2 + (N - n2) = N := by omega
      let x1' := τpow n1 (N - n1) q x1
      let x2' := τpow n2 (N - n2) q x2
      have hΦ1 : Φ N q x1' = Φ n1 q x1 := h1 ▸ hΦ_τpow n1 (N - n1) q x1
      have hΦ2 : Φ N q x2' = Φ n2 q x2 := h2 ▸ hΦ_τpow n2 (N - n2) q x2
      have hsub : Φ N q (x1' - x2') = 0 := by rw [map_sub, hΦ1, hΦ2, heq, sub_self]
      obtain ⟨m, hm⟩ := hΦ_eq_zero N q (x1' - x2') hsub
      have heqm : τpow N m q x1' = τpow N m q x2' := sub_eq_zero.mp (by rw [← map_sub]; exact hm)
      have hg1 : g (N + m) (τpow N m q x1') = g n1 x1 := by
        rw [hcompat_pow g hg N m x1']
        have := hcompat_pow g hg n1 (N - n1) x1
        rwa [h1] at this
      have hg2 : g (N + m) (τpow N m q x2') = g n2 x2 := by
        rw [hcompat_pow g hg N m x2']
        have := hcompat_pow g hg n2 (N - n2) x2
        rwa [h2] at this
      rw [← hg1, heqm, hg2]
    let hfun : C q → M := fun y => g (hΦ_surj q y).choose (hΦ_surj q y).choose_spec.choose
    have hh_comp : ∀ n (x : P q), hfun (Φ n q x) = g n x := fun n x =>
      hwell _ n _ x (hΦ_surj q (Φ n q x)).choose_spec.choose_spec
    let h : C q →ₗ[R] M :=
      { toFun := hfun
        map_add' := fun y1 y2 => by
          obtain ⟨n1, x1, rfl⟩ := hΦ_surj q y1
          obtain ⟨n2, x2, rfl⟩ := hΦ_surj q y2
          let N := max n1 n2
          have h1 : n1 + (N - n1) = N := by omega
          have h2 : n2 + (N - n2) = N := by omega
          let x1' := τpow n1 (N - n1) q x1
          let x2' := τpow n2 (N - n2) q x2
          have hΦ1 : Φ N q x1' = Φ n1 q x1 := h1 ▸ hΦ_τpow n1 (N - n1) q x1
          have hΦ2 : Φ N q x2' = Φ n2 q x2 := h2 ▸ hΦ_τpow n2 (N - n2) q x2
          rw [← hΦ1, ← hΦ2, ← map_add, hh_comp, hh_comp, hh_comp, map_add]
        map_smul' := fun a y => by
          obtain ⟨n, x, rfl⟩ := hΦ_surj q y
          simp only [RingHom.id_apply]
          rw [← map_smul, hh_comp, hh_comp, map_smul] }
    refine ⟨h, fun n => LinearMap.ext fun x => hh_comp n x, fun h' hh' => ?_⟩
    apply LinearMap.ext; intro y
    obtain ⟨n, x, rfl⟩ := hΦ_surj q y
    have h1 := congrFun (congrArg DFunLike.coe (hh' n)) x
    exact h1.trans (hh_comp n x).symm
  · -- Exactness on cohomology (surjectivity)
    intro q y hy
    obtain ⟨n, x, rfl⟩ := hΦ_surj q y
    have hd0 : Φ n (q + 1) (dP n q x) = 0 := by
      have := congrFun (congrArg DFunLike.coe (hΦ_d n q)) x
      change Φ n (q + 1) (dP n q x) = dC q (Φ n q x) at this
      rw [this, hy]
    obtain ⟨m, hm⟩ := hΦ_eq_zero n (q + 1) (dP n q x) hd0
    refine ⟨n + m, τpow n m q x, ?_, hΦ_τpow n m q x⟩
    rw [hdP_τpow n m q x, hm]
  · -- Exactness on cohomology (injectivity, q = 0)
    intro n x _ hbd
    exact hΦ_eq_zero n 0 x hbd
  · -- Exactness on cohomology (injectivity, q = k + 1)
    intro n k x _ hbd
    obtain ⟨z, hz⟩ := hbd
    obtain ⟨n1, w0, rfl⟩ := hΦ_surj k z
    let N := max n n1
    have h1 : n + (N - n) = N := by omega
    have h2 : n1 + (N - n1) = N := by omega
    let x' := τpow n (N - n) (k + 1) x
    let w' := τpow n1 (N - n1) k w0
    have hΦx : Φ N (k + 1) x' = Φ n (k + 1) x := h1 ▸ hΦ_τpow n (N - n) (k + 1) x
    have hΦw : Φ N k w' = Φ n1 k w0 := h2 ▸ hΦ_τpow n1 (N - n1) k w0
    have hdiff0 : Φ N (k + 1) (dP N k w' - x') = 0 := by
      rw [map_sub, hΦx]
      have hd := congrFun (congrArg DFunLike.coe (hΦ_d N k)) w'
      change Φ N (k + 1) (dP N k w') = dC k (Φ N k w') at hd
      rw [hd, hΦw, hz, sub_self]
    obtain ⟨t, ht⟩ := hΦ_eq_zero N (k + 1) (dP N k w' - x') hdiff0
    refine ⟨(N - n) + t, τpow N t k w', ?_⟩
    have hadd : n + ((N - n) + t) = N + t := by omega
    have hmul_x : (fun S : Iq (k + 1) => fS S.1 ^ ((N - n) + t) * x S) = τpow N t (k + 1) x' := by
      funext S
      change fS S.1 ^ ((N - n) + t) * x S = fS S.1 ^ t * (fS S.1 ^ (N - n) * x S)
      rw [pow_add]; ring
    rw [hmul_x, hadd, hdP_τpow N t k w']
    exact sub_eq_zero.mp (by rw [← map_sub]; exact ht)
  · -- Zariski-cover / U = Spec R case (contracting homotopy on each Koszul complex!)
    intro htop
    have hpow_unit : ∀ n : ℕ, ∃ a : Fin r → R, ∑ i : Fin r, a i * f i ^ n = 1 := by
      intro n
      have h1 : (1 : R) ∈ Ideal.span (Set.range fun i => f i ^ n) := by
        rw [ideal_span_pow_eq_top f htop n]; trivial
      rw [Ideal.mem_span_range_iff_exists_fun] at h1
      obtain ⟨a, ha⟩ := h1
      exact ⟨a, by simpa [smul_eq_mul] using ha⟩
    have hcard_ins : ∀ {q : ℕ} (S : Iq q) {i : Fin r}, i ∉ S.1 → (insert i S.1).card = q + 2 :=
      fun {q} S {i} hi => by rw [Finset.card_insert_of_notMem hi, S.2]
    refine ⟨?_, ?_, ?_⟩
    · -- η injective
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h0 : Φ 0 0 (fun _ => a) = 0 := by
        funext S
        change Localization.mk a (⟨fS S.1 ^ 0, 0, rfl⟩ : Submonoid.powers (fS S.1)) = 0
        have := congrFun ha S
        change algebraMap R (Localization.Away (fS S.1)) a = 0 at this
        rw [← Localization.mk_one_eq_algebraMap] at this
        rw [← this]
        exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by dsimp; simp⟩)
      obtain ⟨m, hm⟩ := hΦ_eq_zero 0 0 (fun _ => a) h0
      obtain ⟨c, hc⟩ := hpow_unit m
      have hfa : ∀ i : Fin r, f i ^ m * a = 0 := fun i => by
        have h1 : fS {i} ^ m * a = 0 := congrFun hm ⟨{i}, Finset.card_singleton i⟩
        simpa [fS] using h1
      calc a = 1 * a := (one_mul a).symm
        _ = (∑ i : Fin r, c i * f i ^ m) * a := by rw [hc]
        _ = ∑ i : Fin r, c i * (f i ^ m * a) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hfa i, mul_zero]
    · -- range η = ker (dC 0)
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        change dC 0 (η a) = 0
        have hηΦ : η a = Φ 0 0 (fun _ => a) := by
          funext S
          change algebraMap R (Localization.Away (fS S.1)) a = Localization.mk a _
          rw [← Localization.mk_one_eq_algebraMap]
          exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by dsimp; simp⟩)
        rw [hηΦ]
        have hd := congrFun (congrArg DFunLike.coe (hΦ_d 0 0)) (fun _ => a)
        change Φ 0 1 (dP 0 0 (fun _ => a)) = dC 0 (Φ 0 0 (fun _ => a)) at hd
        rw [← hd]
        have hd0 : dP 0 0 (fun _ => a) = 0 := by
          funext T
          have hpair : ∃ u v : Fin r, u < v ∧ T.1 = {u, v} := by
            obtain ⟨u, v, huv, hT⟩ := Finset.card_eq_two.mp T.2
            rcases lt_or_gt_of_ne huv with h | h
            · exact ⟨u, v, h, hT⟩
            · exact ⟨v, u, h, by rw [hT, Finset.pair_comm]⟩
          obtain ⟨u, v, huv, hT⟩ := hpair
          change ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ 0 * a) = 0
          have hsum : ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ 0 * a) =
              ∑ j ∈ T.1, sgn T.1 j • a := by
            rw [← Finset.sum_attach T.1 (fun j => sgn T.1 j • a)]
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [hsum, hT, Finset.sum_pair (ne_of_lt huv)]
          have hu : sgn ({u, v} : Finset (Fin r)) u = 1 := by
            unfold sgn
            have : ({u, v} : Finset (Fin r)).filter (· < u) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl)
              · exact lt_irrefl _
              · exact not_lt_of_gt huv
            rw [this]; simp
          have hv : sgn ({u, v} : Finset (Fin r)) v = -1 := by
            unfold sgn
            have : ({u, v} : Finset (Fin r)).filter (· < v) = {u} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · rfl
                · exact absurd hx (lt_irrefl _)
              · rintro rfl; exact ⟨Or.inl rfl, huv⟩
            rw [this]; simp
          rw [hu, hv]; simp
        rw [hd0, map_zero]
      · intro y hy
        obtain ⟨n, x, rfl⟩ := hΦ_surj 0 y
        have hd0 : Φ n 1 (dP n 0 x) = 0 := by
          have := congrFun (congrArg DFunLike.coe (hΦ_d n 0)) x
          change Φ n 1 (dP n 0 x) = dC 0 (Φ n 0 x) at this
          rw [this, hy]
        obtain ⟨m, hm⟩ := hΦ_eq_zero n 1 (dP n 0 x) hd0
        let N := n + m
        let x' := τpow n m 0 x
        have hx'0 : dP N 0 x' = 0 := by rw [hdP_τpow n m 0 x, hm]
        have hΦx' : Φ N 0 x' = Φ n 0 x := hΦ_τpow n m 0 x
        obtain ⟨c, hc⟩ := hpow_unit N
        let a : R := ∑ i : Fin r, c i * x' ⟨{i}, Finset.card_singleton i⟩
        refine ⟨a, ?_⟩
        rw [← hΦx']
        -- Prove directly x' {j} = f_j^N * a!
        have hcoord : ∀ j : Fin r, x' ⟨{j}, Finset.card_singleton j⟩ = f j ^ N * a := by
          intro j
          have h1 : ∀ i : Fin r, f j ^ N * x' ⟨{i}, Finset.card_singleton i⟩ =
              f i ^ N * x' ⟨{j}, Finset.card_singleton j⟩ := by
            intro i
            by_cases hij : i = j
            · subst hij; rfl
            · let T : Iq 1 := ⟨{i, j}, Finset.card_pair hij⟩
              have hT := congrFun hx'0 T
              change ∑ k ∈ T.1.attach, sgn T.1 k.1 • (f k.1 ^ N * x' ⟨T.1.erase k.1, _⟩) = 0 at hT
              rw [show ∑ k ∈ T.1.attach, sgn T.1 k.1 • (f k.1 ^ N * x' ⟨T.1.erase k.1, _⟩) =
                  sgn T.1 i • (f i ^ N * x' ⟨{j}, Finset.card_singleton j⟩) +
                  sgn T.1 j • (f j ^ N * x' ⟨{i}, Finset.card_singleton i⟩) by
                have hmemi : i ∈ T.1 := Finset.mem_insert_self i {j}
                have hmemj : j ∈ T.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
                have hTi : T.1.erase i = {j} := by
                  ext z; simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hzi, h | h⟩
                    · exact absurd h hzi
                    · exact h
                  · rintro rfl; exact ⟨Ne.symm hij, Or.inr rfl⟩
                have hTj : T.1.erase j = {i} := by
                  ext z; simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hzj, h | h⟩
                    · exact h
                    · exact absurd h hzj
                  · rintro rfl; exact ⟨hij, Or.inl rfl⟩
                have hsub : T.1.attach = {⟨i, hmemi⟩, ⟨j, hmemj⟩} := by
                  ext ⟨z, hz⟩
                  simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
                  exact Finset.mem_insert.mp hz |>.imp id Finset.mem_singleton.mp
                rw [hsub, Finset.sum_pair (fun h => hij (congrArg Subtype.val h))]
                congr 1
                · congr 2; exact congrArg x' (Subtype.ext hTi)
                · congr 2; exact congrArg x' (Subtype.ext hTj)] at hT
              rcases lt_or_gt_of_ne hij with hlt | hlt
              · have hsi : sgn T.1 i = 1 := by
                  unfold sgn
                  have : T.1.filter (· < i) = ∅ := by
                    ext z; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                    rintro (rfl | rfl)
                    · exact lt_irrefl _
                    · exact not_lt_of_gt hlt
                  rw [this]; simp
                have hsj : sgn T.1 j = -1 := by
                  unfold sgn
                  have : T.1.filter (· < j) = {i} := by
                    ext z; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hz⟩
                      · rfl
                      · exact absurd hz (lt_irrefl _)
                    · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
                  rw [this]; simp
                rw [hsi, hsj] at hT; simp only [one_smul, neg_one_smul] at hT
                rw [← sub_eq_add_neg] at hT
                exact (eq_of_sub_eq_zero hT).symm
              · have hsj : sgn T.1 j = 1 := by
                  unfold sgn
                  have : T.1.filter (· < j) = ∅ := by
                    ext z; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                    rintro (rfl | rfl)
                    · exact not_lt_of_gt hlt
                    · exact lt_irrefl _
                  rw [this]; simp
                have hsi : sgn T.1 i = -1 := by
                  unfold sgn
                  have : T.1.filter (· < i) = {j} := by
                    ext z; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hz⟩
                      · exact absurd hz (lt_irrefl _)
                      · rfl
                    · rintro rfl; exact ⟨Or.inr rfl, hlt⟩
                  rw [this]; simp
                rw [hsi, hsj] at hT; simp only [one_smul, neg_one_smul] at hT
                rw [add_comm, ← sub_eq_add_neg] at hT
                exact eq_of_sub_eq_zero hT
          calc x' ⟨{j}, Finset.card_singleton j⟩
              = (∑ i : Fin r, c i * f i ^ N) * x' ⟨{j}, Finset.card_singleton j⟩ := by rw [hc, one_mul]
            _ = ∑ i : Fin r, c i * (f i ^ N * x' ⟨{j}, Finset.card_singleton j⟩) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin r, c i * (f j ^ N * x' ⟨{i}, Finset.card_singleton i⟩) := by
                refine Finset.sum_congr rfl fun i _ => by rw [h1 i]
            _ = f j ^ N * ∑ i : Fin r, c i * x' ⟨{i}, Finset.card_singleton i⟩ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        funext S
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp S.2
        have hSeq : S = ⟨{j}, Finset.card_singleton j⟩ := Subtype.ext hj
        rw [hSeq]
        change algebraMap R (Localization.Away (fS {j})) a =
          Localization.mk (x' ⟨{j}, Finset.card_singleton j⟩)
            (⟨fS {j} ^ N, N, rfl⟩ : Submonoid.powers (fS {j}))
        rw [hcoord j, ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        exact ⟨1, by dsimp [fS]; simp⟩
    · -- range (dC q) = ker (dC (q + 1)) via contracting homotopy on P!
      intro q
      apply le_antisymm
      · rintro _ ⟨z, rfl⟩
        exact congrFun (congrArg DFunLike.coe (hdC_sq q)) z
      · intro y hy
        obtain ⟨n, x, rfl⟩ := hΦ_surj (q + 1) y
        have hd0 : Φ n (q + 2) (dP n (q + 1) x) = 0 := by
          have := congrFun (congrArg DFunLike.coe (hΦ_d n (q + 1))) x
          change Φ n (q + 2) (dP n (q + 1) x) = dC (q + 1) (Φ n (q + 1) x) at this
          rw [this, hy]
        obtain ⟨m, hm⟩ := hΦ_eq_zero n (q + 2) (dP n (q + 1) x) hd0
        let N := n + m
        let x' := τpow n m (q + 1) x
        have hx'0 : dP N (q + 1) x' = 0 := by rw [hdP_τpow n m (q + 1) x, hm]
        have hΦx' : Φ N (q + 1) x' = Φ n (q + 1) x := hΦ_τpow n m (q + 1) x
        obtain ⟨c, hc⟩ := hpow_unit N
        -- Contracting homotopy s : P (k + 1) → P k
        let s : ∀ k : ℕ, P (k + 1) → P k := fun k z S =>
          ∑ i : Fin r,
            if hi : i ∈ S.1 then 0
            else sgn (insert i S.1) i • (c i * z ⟨insert i S.1, hcard_ins S hi⟩)
        have hhtpy : ∀ (k : ℕ) (z : P (k + 1)),
            dP N k (s k z) + s (k + 1) (dP N (k + 1) z) = z := by
          intro k z
          funext T
          let z' : Finset (Fin r) → R := fun S => if h : S.card = k + 2 then z ⟨S, h⟩ else 0
          have hz'_eq : ∀ (S : Finset (Fin r)) (hS : S.card = k + 2), z ⟨S, hS⟩ = z' S :=
            fun S hS => by dsimp only [z']; rw [dif_pos hS]
          have h1_rew : (dP N k (s k z)) T =
              ∑ j ∈ T.1, ∑ i : Fin r,
                if i ∈ T.1.erase j then 0
                else (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                  (c i * f j ^ N * z' (insert i (T.1.erase j))) := by
            change ∑ j ∈ T.1.attach, sgn T.1 j.1 • (f j.1 ^ N *
              ∑ i : Fin r, if hi : i ∈ T.1.erase j.1 then 0
                else sgn (insert i (T.1.erase j.1)) i • (c i * z ⟨insert i (T.1.erase j.1), hcard_ins ⟨T.1.erase j.1, hcard_erase T j⟩ hi⟩)) = _
            rw [← Finset.sum_attach T.1]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ T.1.erase j.1
            · simp [hi]
            · simp only [dif_neg hi, if_neg hi, hz'_eq, zsmul_eq_mul]; push_cast; ring
          have h1_split : (dP N k (s k z)) T =
              (∑ j ∈ T.1, c j * f j ^ N) * z' T.1 +
              ∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                  (c i * f j ^ N * z' (insert i (T.1.erase j))) := by
            rw [h1_rew]
            have hswap : ∑ j ∈ T.1, ∑ i : Fin r,
                (if i ∈ T.1.erase j then 0
                 else (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                   (c i * f j ^ N * z' (insert i (T.1.erase j)))) =
                ∑ i : Fin r, ∑ j ∈ T.1,
                  (if i ∈ T.1.erase j then 0
                   else (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                     (c i * f j ^ N * z' (insert i (T.1.erase j)))) := Finset.sum_comm
            rw [hswap, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T.1)]
            congr 1
            · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.sum_eq_single i]
              · have hni : i ∉ T.1.erase i := Finset.notMem_erase i T.1
                rw [if_neg hni, Finset.insert_erase hi,
                  show sgn T.1 i * sgn T.1 i = 1 from sgn_sq T.1 i, one_smul]
              · intro j _ hji
                exact if_pos (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
              · intro hnot; exact absurd hi hnot
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hni : i ∉ T.1 := (Finset.mem_filter.mp hi).2
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : i ∉ T.1.erase j := fun hm => hni (Finset.mem_erase.mp hm).2
              rw [if_neg hne]
          have h2_rew : (s (k + 1) (dP N (k + 1) z)) T =
              ∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ insert i T.1,
                (sgn (insert i T.1) i * sgn (insert i T.1) j) •
                  (c i * f j ^ N * z' ((insert i T.1).erase j)) := by
            change ∑ i : Fin r, (if hi : i ∈ T.1 then 0
              else sgn (insert i T.1) i • (c i *
                ∑ j ∈ (insert i T.1).attach, sgn (insert i T.1) j.1 •
                  (f j.1 ^ N * z ⟨(insert i T.1).erase j.1, hcard_erase ⟨insert i T.1, hcard_ins T hi⟩ j⟩))) = _
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T.1)]
            have h0 : ∑ i ∈ Finset.univ.filter (· ∈ T.1),
                (if hi : i ∈ T.1 then 0
                 else sgn (insert i T.1) i • (c i *
                   ∑ j ∈ (insert i T.1).attach, sgn (insert i T.1) j.1 •
                     (f j.1 ^ N * z ⟨(insert i T.1).erase j.1, hcard_erase ⟨insert i T.1, hcard_ins T hi⟩ j⟩))) = 0 :=
              Finset.sum_eq_zero fun i hi => dif_pos (Finset.mem_filter.mp hi).2
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hni : i ∉ T.1 := (Finset.mem_filter.mp hi).2
            rw [dif_neg hni, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_attach (insert i T.1)]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hz'_eq]; simp only [zsmul_eq_mul]; push_cast; ring
          have h2_split : (s (k + 1) (dP N (k + 1) z)) T =
              (∑ i ∈ Finset.univ.filter (· ∉ T.1), c i * f i ^ N) * z' T.1 +
              ∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                (sgn (insert i T.1) i * sgn (insert i T.1) j) •
                  (c i * f j ^ N * z' (insert i (T.1.erase j))) := by
            rw [h2_rew, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hni : i ∉ T.1 := (Finset.mem_filter.mp hi).2
            rw [Finset.sum_insert hni, Finset.erase_insert hni,
              show sgn (insert i T.1) i * sgn (insert i T.1) i = 1 from sgn_sq _ _, one_smul]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hij : i ≠ j := fun h => hni (h ▸ hj)
            rw [Finset.erase_insert_of_ne hij]
          change (dP N k (s k z)) T + (s (k + 1) (dP N (k + 1) z)) T = z T
          rw [h1_split, h2_split, hz'_eq T.1 T.2]
          have hdiag : (∑ j ∈ T.1, c j * f j ^ N) * z' T.1 +
              (∑ i ∈ Finset.univ.filter (· ∉ T.1), c i * f i ^ N) * z' T.1 = z' T.1 := by
            rw [← add_mul]
            have htot : (∑ j ∈ T.1, c j * f j ^ N) +
                ∑ i ∈ Finset.univ.filter (· ∉ T.1), c i * f i ^ N = ∑ i : Fin r, c i * f i ^ N := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T.1),
                Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [htot, hc, one_mul]
          have hoff : (∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                  (c i * f j ^ N * z' (insert i (T.1.erase j)))) +
              (∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                (sgn (insert i T.1) i * sgn (insert i T.1) j) •
                  (c i * f j ^ N * z' (insert i (T.1.erase j)))) = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hni : i ∉ T.1 := (Finset.mem_filter.mp hi).2
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [← add_smul, sgn_insert_cancel T.1 hni hj, zero_smul]
          calc ((∑ j ∈ T.1, c j * f j ^ N) * z' T.1 +
                ∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                  (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                    (c i * f j ^ N * z' (insert i (T.1.erase j)))) +
               ((∑ i ∈ Finset.univ.filter (· ∉ T.1), c i * f i ^ N) * z' T.1 +
                ∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                  (sgn (insert i T.1) i * sgn (insert i T.1) j) •
                    (c i * f j ^ N * z' (insert i (T.1.erase j))))
              = ((∑ j ∈ T.1, c j * f j ^ N) * z' T.1 +
                 (∑ i ∈ Finset.univ.filter (· ∉ T.1), c i * f i ^ N) * z' T.1) +
                ((∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                  (sgn T.1 j * sgn (insert i (T.1.erase j)) i) •
                    (c i * f j ^ N * z' (insert i (T.1.erase j)))) +
                 (∑ i ∈ Finset.univ.filter (· ∉ T.1), ∑ j ∈ T.1,
                  (sgn (insert i T.1) i * sgn (insert i T.1) j) •
                    (c i * f j ^ N * z' (insert i (T.1.erase j))))) := by abel
            _ = z' T.1 + 0 := by rw [hdiag, hoff]
            _ = z' T.1 := add_zero _
        have hEq : dP N q (s q x') = x' := by
          have := hhtpy q x'
          rw [hx'0, show s (q + 1) 0 = 0 by
            funext S
            change ∑ i : Fin r, (if h : i ∈ S.1 then 0 else sgn (insert i S.1) i • (c i * (0 : R))) = 0
            simp, add_zero] at this
          exact this
        refine ⟨Φ N q (s q x'), ?_⟩
        rw [← hΦx']
        have hstep : dC q (Φ N q (s q x')) = Φ N (q + 1) (dP N q (s q x')) :=
          (congrFun (congrArg DFunLike.coe (hΦ_d N q)) (s q x')).symm
        exact hstep.trans (congrArg (Φ N (q + 1)) hEq)
