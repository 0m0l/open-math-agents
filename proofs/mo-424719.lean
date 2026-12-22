import OMAStatements.S_mo_424719

namespace OMA.P_mo_424719

open OMA.S_mo_424719 Polynomial

abbrev cutMk {A : Type*} [CommRing A] (s : A) : A →+* Cut s :=
  Ideal.Quotient.mk _

lemma cutMk_zero_iff {A : Type*} [CommRing A] {s g : A} :
    cutMk s g = 0 ↔ s ∣ g :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma regular_of_ne_zero {A : Type*} [CommRing A] [IsDomain A] {s : A} (hs : s ≠ 0) :
    RegularEquation s :=
  fun _ h => (mul_eq_zero.mp h).resolve_left hs

lemma regular_one {A : Type*} [CommRing A] : RegularEquation (1 : A) :=
  fun g h => by simpa using h

lemma regular_mul {A : Type*} [CommRing A] {s t : A}
    (hs : RegularEquation s) (ht : RegularEquation t) : RegularEquation (s * t) :=
  fun g h => ht g (hs (t * g) (by simpa only [mul_assoc] using h))

lemma prime_regular_iff_flat (A : Type*) [CommRing A] :
    Module.Flat ℤ A ↔ ∀ q : ℕ, q.Prime → RegularEquation (q : A) := by
  constructor
  · intro h q hq g hg
    let : Module.Flat ℤ A := h
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    apply (smul_eq_zero_iff_right (M := A) hqz).mp
    simpa [Algebra.smul_def] using hg
  · intro h
    have hn (n : ℕ) : n ≠ 0 → RegularEquation (n : A) := by
      induction n using Nat.recOnMul with
      | zero => simp
      | one => intro _; simpa using (regular_one (A := A))
      | prime q hq => exact fun _ => h q hq
      | mul a b ha hb =>
        intro hab
        rw [Nat.cast_mul]
        exact regular_mul (ha (left_ne_zero_of_mul hab)) (hb (right_ne_zero_of_mul hab))
    let : Module.IsTorsionFree ℤ A := .of_smul_eq_zero (by
      intro n g hg
      by_cases hnz : n = 0
      · exact Or.inl hnz
      right
      cases n with
      | ofNat n =>
        apply hn n (fun h => hnz (by subst n; rfl)) g
        simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom, Int.ofNat_eq_natCast, Int.cast_natCast] using hg
      | negSucc n =>
        exact hn (n + 1) (Nat.succ_ne_zero _) g (by
          simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom,
            Int.cast_negSucc, neg_mul,
            neg_eq_zero] using hg))
    infer_instance

/-- Transfer regularity across two successive cuts. -/
lemma swap_cuts {A : Type*} [CommRing A] {s d : A} (hd : RegularEquation d)
    (hsd : RegularEquation (cutMk d s)) : RegularEquation (cutMk s d) := by
  rintro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, cutMk_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  have hy : cutMk d k = 0 := by
    apply hsd
    rw [← map_mul, ← hk, map_mul, cutMk_zero_iff.mpr (dvd_refl d), zero_mul]
  obtain ⟨t, rfl⟩ := cutMk_zero_iff.mp hy
  have hsub : d * (g - s * t) = 0 := by
    rw [mul_sub, hk]
    ring
  exact cutMk_zero_iff.mpr ⟨t, sub_eq_zero.mp (hd _ hsub)⟩

lemma flat_cut_iff {A : Type*} [CommRing A] {s : A} (hs : RegularEquation s)
    (hA : ∀ q : ℕ, q.Prime → RegularEquation (q : A)) :
    Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s := by
  rw [prime_regular_iff_flat]
  constructor
  · intro h q hq
    exact swap_cuts hs (by simpa only [map_natCast] using h q hq)
  · intro h q hq
    simpa only [map_natCast] using swap_cuts (hA q hq) (h q hq)

lemma regular_cut_of_map {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    {s d : A} (φ : A →+* B) (hker : ∀ g, φ g = 0 ↔ d ∣ g) (hs : φ s ≠ 0) :
    RegularEquation (cutMk d s) := by
  intro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, cutMk_zero_iff] at hx
  exact cutMk_zero_iff.mpr ((hker g).mp
    (regular_of_ne_zero hs _ (by rw [← map_mul]; exact (hker _).mpr hx)))

lemma mapRingHom_zero_iff {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (d : A) (hker : ∀ x, φ x = 0 ↔ d ∣ x) (g : Polynomial A) :
    mapRingHom φ g = 0 ↔ (C d : Polynomial A) ∣ g := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    apply (hker _).mp
    simpa only [coe_mapRingHom, coeff_map, coeff_zero] using
      congrArg (fun f : B[X] => f.coeff i) h
  · intro h
    ext i
    simpa only [coe_mapRingHom, coeff_map, coeff_zero] using (hker _).mpr (h i)

lemma eval_zero_iff {A : Type*} [CommRing A] (g : Polynomial A) :
    evalRingHom 0 g = 0 ↔ X ∣ g := by
  rw [X_dvd_iff]
  change g.eval 0 = 0 ↔ _
  rw [coeff_zero_eq_eval_zero]

noncomputable abbrev nodeRelation (p : ℕ) : Plane := C (X : Line) * X - C (C (p : ℤ))

lemma line_prime_regular (q : ℕ) (hq : q.Prime) : RegularEquation (q : Line) :=
  regular_of_ne_zero (by exact_mod_cast hq.ne_zero)

lemma node_prime_regular (p q : ℕ) (hq : q.Prime) :
    RegularEquation (q : NodeChart p) := by
  let : Fact q.Prime := ⟨hq⟩
  let φ : Plane →+* Polynomial (Polynomial (ZMod q)) :=
    mapRingHom (mapRingHom (Int.castRingHom (ZMod q)))
  have hker (g : Plane) : φ g = 0 ↔ (q : Plane) ∣ g := by
    simpa only [φ, map_natCast] using
      mapRingHom_zero_iff _ (C (q : ℤ))
        (mapRingHom_zero_iff _ (q : ℤ) (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a q)) g
  have hrel : φ (nodeRelation p) ≠ 0 := by
    intro h
    have hc := congrArg (fun f : Polynomial (Polynomial (ZMod q)) => f.coeff 1) h
    simp [φ, nodeRelation, coeff_sub] at hc
  have h := swap_cuts
    (regular_of_ne_zero (A := Plane) (s := (q : Plane)) (by exact_mod_cast hq.ne_zero))
    (regular_cut_of_map φ hker hrel)
  simpa only [map_natCast] using h

lemma node_u_regular (p : ℕ) (hp : p.Prime) :
    RegularEquation (cutMk (nodeRelation p) (C (X : Line))) := by
  let φ : Plane →+* Line := mapRingHom (evalRingHom (0 : ℤ))
  apply swap_cuts (regular_of_ne_zero (by simp : (C (X : Line) : Plane) ≠ 0))
  refine regular_cut_of_map φ (mapRingHom_zero_iff _ _ eval_zero_iff) ?_
  simp [φ, nodeRelation, hp.ne_zero]

lemma node_v_regular (p : ℕ) (hp : p.Prime) :
    RegularEquation (cutMk (nodeRelation p) (X : Plane)) := by
  apply swap_cuts (regular_of_ne_zero (X_ne_zero : (X : Plane) ≠ 0))
  refine regular_cut_of_map (evalRingHom (0 : Line)) eval_zero_iff ?_
  simp [nodeRelation, hp.ne_zero]

lemma tangent_cut_not_flat (p : ℕ) (hp : p.Prime) :
    ¬ Module.Flat ℤ (Cut (C (p : ℤ) * (X : Line) ^ 2)) := by
  intro h
  let s : Line := C (p : ℤ) * X ^ 2
  have hkill : (p : Cut s) * cutMk s (X ^ 2) = 0 := by
    rw [← map_natCast (cutMk s) p, ← map_mul, cutMk_zero_iff]
    simp [s]
  have hdiv : s ∣ (X : Line) ^ 2 :=
    cutMk_zero_iff.mp ((prime_regular_iff_flat _).mp h p hp _ hkill)
  have hc : C (p : ℤ) ∣ (X : Line) ^ 2 := (dvd_mul_right _ _).trans hdiv
  have hi := (C_dvd_iff_dvd_coeff _ _).mp hc 2
  have hunit : (p : ℤ) ∣ 1 := by simpa [coeff_X_pow] using hi
  have hnat : p ∣ 1 := by exact_mod_cast hunit
  exact hp.ne_one (Nat.dvd_one.mp hnat)

lemma line_X_fiber_regular : RegularOnClosedFibers (X : Line) := by
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  let φ := mapRingHom (Int.castRingHom (ZMod q))
  have hker (g : Line) : φ g = 0 ↔ (q : Line) ∣ g := by
    simpa only [φ, map_natCast] using mapRingHom_zero_iff _ (q : ℤ)
      (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a q) g
  exact regular_cut_of_map φ hker (by simp [φ])

lemma effective_zero (p : ℕ) (hp : p.Prime) : Effective p 1 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [eqOnZero] using (regular_one (A := Line))
  · simpa [eqOnOne, eqOnZero] using
      (regular_of_ne_zero (by simp [hp.ne_zero] : C (p : ℤ) * (X : Line) ^ 2 ≠ 0))
  · simpa [eqOnTwo, nodeRelation] using node_u_regular p hp

lemma effective_one (p : ℕ) (hp : p.Prime) : Effective p 0 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [eqOnZero] using
      (regular_of_ne_zero (by simp [hp.ne_zero] : C (p : ℤ) * (X : Line) ^ 2 ≠ 0))
  · simpa [eqOnOne, eqOnZero] using (regular_one (A := Line))
  · simpa [eqOnTwo, nodeRelation] using node_v_regular p hp

lemma hyperplane_flat_iff (p : ℕ) (a b c : ℤ) (he : Effective p a b c) :
    FlatOverBase p a b c ↔
      RegularOnClosedFibers (eqOnZero p a b c) ∧
      RegularOnClosedFibers (eqOnOne p a b c) ∧
      RegularOnClosedFibers (eqOnTwo p a b c) := by
  unfold FlatOverBase
  rw [flat_cut_iff he.1 line_prime_regular, flat_cut_iff he.2.1 line_prime_regular,
    flat_cut_iff he.2.2 (node_prime_regular p)]

lemma relative_two (p : ℕ) : Effective p 0 0 1 ∧ FlatOverBase p 0 0 1 := by
  have h0 : eqOnZero p 0 0 1 = X := by simp [eqOnZero]
  have h1 : eqOnOne p 0 0 1 = X := by simp [eqOnOne, eqOnZero]
  have h2 : eqOnTwo p 0 0 1 = 1 := by simp [eqOnTwo]
  have he : Effective p 0 0 1 := by
    unfold Effective
    rw [h0, h1, h2]
    exact ⟨regular_of_ne_zero X_ne_zero, regular_of_ne_zero X_ne_zero, regular_one⟩
  refine ⟨he, (hyperplane_flat_iff p 0 0 1 he).mpr ?_⟩
  rw [h0, h1, h2]
  exact ⟨line_X_fiber_regular, line_X_fiber_regular, fun q _ => by simpa using
    (regular_one (A := Cut (q : NodeChart p)))⟩

end OMA.P_mo_424719

open OMA.P_mo_424719 OMA.S_mo_424719

theorem OMA.solution : type_of% @OMA.S_mo_424719.main := by
  intro p hp
  refine ⟨⟨effective_zero p hp, ?_⟩, ⟨effective_one p hp, ?_⟩,
    relative_two p, hyperplane_flat_iff p⟩
  · intro h
    have heq : eqOnOne p 1 0 0 = Polynomial.C (p : ℤ) * (Polynomial.X : Line) ^ 2 := by
      simp [eqOnOne, eqOnZero]
    have hf := h.2.1
    rw [heq] at hf
    exact tangent_cut_not_flat p hp hf
  · intro h
    have heq : eqOnZero p 0 1 0 = Polynomial.C (p : ℤ) * (Polynomial.X : Line) ^ 2 := by
      simp [eqOnZero]
    have hf := h.1
    rw [heq] at hf
    exact tangent_cut_not_flat p hp hf
