import OMAStatements.S_wpc_lang_trotter_conjecture
import Mathlib

/-!
# Lang–Trotter from a bounded index and sampling on geometric grids

H1 asks only that the image have bounded index along some cofinal
sequence of factorial levels, H2 for Frobenius compatibility, H3
for averaged inequalities at arbitrarily large fixed moduli. The
result includes the supersingular trace.

We descend coordinates by multiplication on torsion, and prove
choice independence by conjugation. The indices are integers by
Lagrange and monotone by lifting. Once an index stops growing,
the Galois image necessarily fills the available lifts.

For k = n+1 composite, all prime factors are already present in n!.
For k prime we compute the trace fibers of GL₂ over the new field.
The resulting factors are 1 for an old-prime lift, k²/(k²-1)
for new k dividing the trace, and 1-1/((k-1)(k²-1)) otherwise.
Two monotone envelopes give explicit bounds and the finite-level
positivity test. Compare N. Jones, Averages of elliptic curve constants,
§2.1, for the open-image and Euler product description.

For the horizontal part put f(t) = N(t²) log(t²) above 1 and zero below.
Only bounds on 2/t² times its integral at (1+1/n)^i are requested.
The starting index may depend arbitrarily on the modulus. The proof
recovers the exact growth of the unsmoothed count using adjacent
secant slopes. Positivity supplies local finiteness even with ncard.
The averaged prime inequalities in H3 remain conjectural.

Credit: @rautej1. Two finite-case lemmas credited at their source below.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R2
open OMA.S_wpc_lang_trotter_conjecture
open Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem vertical (E : WeierstrassCurve ℚ) (hOpen :
    ∃ B : ℕ, ∃ᶠ n : ℕ in atTop,
      ∃ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
        {M : Matrix (Fin 2) (Fin 2) (ZMod n.factorial) | IsUnit M.det}.ncard ≤
          (galoisImage c).ncard * B) :
    ∃ (x : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial)) (N : ℕ),
      2 ≤ N ∧ ∀ r : ℤ, ∃ C : ℝ, 0 ≤ C ∧
        Tendsto (fun n => traceDensity (x n) r) atTop (𝓝 C) ∧
        ∀ n ≥ N, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
          ((1 - 1/(n:ℝ)) * traceDensity c r ≤ C ∧
            C ≤ traceDensity c r / (1 - 1/(n:ℝ))) ∧
          (0 < C ↔ ∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)) := by
  classical
  let Mat (m : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod m)
  let Data4 (m : ℕ) := ZMod m × ZMod m × ZMod m × ZMod m

  let pack {m : ℕ} (u : Data4 m) : Mat m :=
    !![u.2.1, u.2.2.1; u.2.2.2, u.1 - u.2.1]

  let unpack {m : ℕ} (M : Mat m) : Data4 m :=
    (M.trace, M 0 0, M 0 1, M 1 0)

  have unpack_pack {m : ℕ} (u : Data4 m) : unpack (pack u) = u := by
    simp [unpack, pack, Matrix.trace_fin_two]

  have pack_unpack {m : ℕ} (M : Mat m) : pack (unpack M) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pack, unpack, Matrix.trace_fin_two]

  let code (m : ℕ) : Mat m ≃ Data4 m := ⟨unpack, pack, pack_unpack, unpack_pack⟩

  let slice {m : ℕ} (A : Set (Mat m)) (r : ℤ) := {M ∈ A | M.trace = (r : ZMod m)}

  let density {m : ℕ} (A : Set (Mat m)) (r : ℤ) : ℝ :=
    (m : ℝ) * ((slice A r).ncard : ℝ) / A.ncard

  let nonsing (m : ℕ) : Set (Mat m) := {M | M.det ≠ 0}

  have count_by {α β : Type} [Fintype β] (A : Set α) (e : β ≃ α)
      (P : β → Prop) [DecidablePred P] (h : ∀ x, P x ↔ e x ∈ A) :
      (A.ncard : ℝ) = ∑ x, if P x then (1:ℝ) else 0 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (e.subtypeEquiv h), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    push_cast
    rfl

  have entry_count {p : ℕ} [Fact p.Prime] (d b : ZMod p) :
      (∑ c : ZMod p, if d - b*c ≠ 0 then (1 : ℝ) else 0) =
        ((p:ℝ)-1) + (if b = 0 then 1 - (if d = 0 then (p:ℝ) else 0) else 0) := by
    by_cases hb : b = 0
    · subst b
      by_cases hd : d = 0 <;> simp [hd, ZMod.card]
    have he (c : ZMod p) : (if d - b*c ≠ 0 then (1:ℝ) else 0) =
        1 - (if d / b = c then (1:ℝ) else 0) := by
      by_cases h : d = b * c <;> simp [div_eq_iff hb, mul_comm c b, sub_eq_zero, h]
    simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, Fintype.sum_ite_eq, if_neg hb, add_zero]

  have pair_count {p : ℕ} [Fact p.Prime] (d : ZMod p) :
      (∑ b : ZMod p, ∑ c : ZMod p, if d - b*c ≠ 0 then (1 : ℝ) else 0) =
      ((p:ℝ)*((p:ℝ)-1)+1) - (if d = 0 then (p:ℝ) else 0) := by
    simp only [entry_count, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Fintype.sum_ite_eq']
    ring

  have fixed_count {p : ℕ} [Fact p.Prime] (t : ZMod p) :
      (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        if a*(t-a)-b*c ≠ 0 then (1 : ℝ) else 0) =
      (p:ℝ)^2 * (p-1 : ℝ) - p + (if t = 0 then (p:ℝ) else 0) := by
    have hh (a : ZMod p) : (if a * (t-a) = 0 then (p:ℝ) else 0) =
        (if a = 0 then (p:ℝ) else 0) + (if t = a then (p:ℝ) else 0) -
          (if a = 0 then (if t = 0 then (p:ℝ) else 0) else 0) := by
      by_cases ha : a = 0
      · subst a
        simp
      · simp [mul_eq_zero, sub_eq_zero, ha]
    simp only [pair_count, hh, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Fintype.sum_ite_eq, Fintype.sum_ite_eq']
    ring

  have total_count (p : ℕ) [Fact p.Prime] :
      ((nonsing p).ncard : ℝ) = p * (p-1 : ℝ) * ((p:ℝ)^2-1) := by
    rw [count_by (nonsing p) (code p).symm
      (fun u => u.2.1 * (u.1-u.2.1) - u.2.2.1*u.2.2.2 ≠ 0)
      (by intro u; simp [code, pack, nonsing, Matrix.det_fin_two])]
    simp only [Data4, Fintype.sum_prod_type, fixed_count, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Fintype.sum_ite_eq']
    ring

  have slice_count (p : ℕ) [Fact p.Prime] (r : ℤ) :
      ((slice (nonsing p) r).ncard : ℝ) =
        (p:ℝ)^2 * (p-1 : ℝ) - p + (if (r : ZMod p) = 0 then (p:ℝ) else 0) := by
    rw [count_by (slice (nonsing p) r) (code p).symm
      (fun u => u.1 = (r : ZMod p) ∧ u.2.1 * (u.1-u.2.1) - u.2.2.1*u.2.2.2 ≠ 0)
      (by intro u; simp [code, pack, slice, nonsing, Matrix.det_fin_two, Matrix.trace_fin_two, and_comm])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (r : ZMod p)]
    · simpa only [Fintype.sum_prod_type, true_and] using fixed_count (r : ZMod p)
    · intro a _ ha
      simp [ha]
    · simp

  have prime_density (p : ℕ) [hp : Fact p.Prime] (r : ℤ) :
      density (nonsing p) r =
        if (r : ZMod p) = 0 then 1 + 1 / ((p:ℝ)^2 - 1)
        else 1 - 1 / (((p:ℝ)-1) * ((p:ℝ)^2-1)) := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p:ℝ)^2 - 1 ≠ 0 := by nlinarith
    have h3 : (p:ℝ) ≠ 0 := by linarith
    unfold density
    rw [total_count, slice_count]
    split <;> field_simp <;> ring

  have all_count (k : ℕ) [NeZero k] :
      ((Set.univ : Set (Mat k)).ncard : ℝ) = (k:ℝ)^4 := by
    classical
    rw [count_by _ (code k).symm (fun _ => True) (by simp)]
    simp [Data4, ZMod.card]
    ring

  have all_slice (k : ℕ) [NeZero k] (r : ℤ) :
      ((slice (Set.univ : Set (Mat k)) r).ncard : ℝ) = (k:ℝ)^3 := by
    classical
    rw [count_by _ (code k).symm (fun u => u.1 = (r : ZMod k))
      (by intro u; simp [slice, code, pack, Matrix.trace_fin_two])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (r : ZMod k)]
    · simp [ZMod.card]
      ring
    · intro a _ ha
      simp [ha]
    · simp

  have all_density (k : ℕ) [NeZero k] (r : ℤ) :
      density (Set.univ : Set (Mat k)) r = 1 := by
    have h : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    unfold density
    rw [all_count, all_slice]
    field_simp

  let rem {m N : ℕ} (h : m ∣ N) : ZMod N →+* ZMod m :=
    ZMod.castHom h _

  let restrictM {m N : ℕ} (h : m ∣ N) (M : Mat N) : Mat m :=
    M.map (rem h)

  let combine {k m : ℕ} (e : ZMod (k*m) ≃ ZMod k × ZMod m) :
      Data4 (k*m) ≃ Data4 k × Data4 m := {
    toFun x := (((e x.1).1, (e x.2.1).1, (e x.2.2.1).1, (e x.2.2.2).1),
      ((e x.1).2, (e x.2.1).2, (e x.2.2.1).2, (e x.2.2.2).2))
    invFun y := (e.symm (y.1.1, y.2.1), e.symm (y.1.2.1, y.2.2.1),
      e.symm (y.1.2.2.1, y.2.2.2.1), e.symm (y.1.2.2.2, y.2.2.2.2))
    left_inv x := by simp
    right_inv y := by simp

  }
  let splitM {k m : ℕ} (e : ZMod (k*m) ≃ ZMod k × ZMod m) :
      Mat (k*m) ≃ Mat k × Mat m :=
    ((code _).trans (combine e)).trans ((code k).symm.prodCongr (code m).symm)

  have split_trace {k m : ℕ} (e : ZMod (k*m) ≃ ZMod k × ZMod m) (M : Mat (k*m)) :
      ((splitM e M).1.trace, (splitM e M).2.trace) = e M.trace := by
    simp [splitM, code, unpack, pack, combine, Matrix.trace_fin_two]

  have split_snd {k m : ℕ} (e : ZMod (k*m) ≃ ZMod k × ZMod m)
      (he : ∀ x, (e x).2 = rem (dvd_mul_left m k) x) (M : Mat (k*m)) :
      (splitM e M).2 = restrictM (dvd_mul_left m k) M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitM, code, combine, pack, unpack, restrictM, he, Matrix.trace_fin_two]

  have split_fst {k m : ℕ} (e : ZMod (k*m) ≃ ZMod k × ZMod m)
      (he : ∀ x, (e x).1 = rem (dvd_mul_right k m) x) (M : Mat (k*m)) :
      (splitM e M).1 = restrictM (dvd_mul_right k m) M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitM, code, combine, pack, unpack, restrictM, he, Matrix.trace_fin_two]

  have fiber_split {k m : ℕ} [NeZero k] [NeZero m] :
      ∃ e : ZMod (k*m) ≃ ZMod k × ZMod m, ∀ x, (e x).2 = rem (dvd_mul_left m k) x := by
    let f : ZMod (k*m) → ZMod k × ZMod m :=
      fun x => (↑(x.val / m), rem (dvd_mul_left m k) x)
    have hinj : Function.Injective f := by
      intro x y he
      have hu (z : ZMod (k*m)) : (f z).1.val = z.val / m := by
        exact ZMod.val_natCast_of_lt (by
          rw [Nat.div_lt_iff_lt_mul (NeZero.pos m)]
          exact z.val_lt)
      have hv (z : ZMod (k*m)) : (f z).2.val = z.val % m := by
        simp only [f, rem, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
      have hq := (hu x).symm.trans ((congrArg (fun u => (u.1 : ZMod k).val) he).trans (hu y))
      have hr := (hv x).symm.trans ((congrArg (fun u => (u.2 : ZMod m).val) he).trans (hv y))
      apply ZMod.val_injective
      have a := Nat.mod_add_div x.val m
      rw [hq, hr, Nat.mod_add_div] at a
      exact a.symm
    have bi : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [ZMod.card]⟩
    exact ⟨Equiv.ofBijective f bi, fun x => rfl⟩

  have product_count {α β γ : Type} (e : α ≃ β × γ) (S : Set α) (B : Set β) (C : Set γ)
      (he : ∀ x, x ∈ S ↔ (e x).1 ∈ B ∧ (e x).2 ∈ C) :
      S.ncard = B.ncard * C.ncard := by
    rw [← Set.ncard_prod, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.subtypeEquiv he)

  have product_density {k m : ℕ}
      (e : ZMod (k*m) ≃ ZMod k × ZMod m) (A : Set (Mat (k*m)))
      (B : Set (Mat k)) (C : Set (Mat m)) (r s : ℤ)
      (hr : e (r : ZMod (k*m)) = ((s : ZMod k), (r : ZMod m)))
      (he : ∀ M, M ∈ A ↔ (splitM e M).1 ∈ B ∧ (splitM e M).2 ∈ C) :
      density A r = density B s * density C r := by
    have hs : (slice A r).ncard = (slice B s).ncard * (slice C r).ncard := by
      apply product_count (splitM e)
      intro M
      have ht : M.trace = (r : ZMod (k*m)) ↔
          (splitM e M).1.trace = (s : ZMod k) ∧ (splitM e M).2.trace = (r : ZMod m) := by
        rw [← e.injective.eq_iff, hr, ← split_trace, Prod.mk.injEq]
      simp only [slice, Set.mem_ofPred_eq, he, ht]
      tauto
    unfold density
    rw [hs, product_count _ _ _ _ he]
    push_cast
    ring

  let FullLift {k m : ℕ} (C : Set (Mat m)) (A : Set (Mat (k*m))) : Prop :=
    ∀ M, M ∈ A ↔ restrictM (dvd_mul_left m k) M ∈ C ∧
      (k.Prime → (restrictM (dvd_mul_right k m) M).det ≠ 0)

  let factorAt (k : ℕ) (r : ℤ) : ℝ :=
    if k.Prime then
      if (r : ZMod k) = 0 then 1 + 1 / ((k:ℝ)^2 - 1)
      else 1 - 1 / (((k:ℝ)-1) * ((k:ℝ)^2-1))
    else 1

  have full_lift_density {k m : ℕ} [NeZero k] [NeZero m]
      (C : Set (Mat m)) (A : Set (Mat (k*m))) (h : FullLift C A)
      (hc : k.Prime → Nat.Coprime k m) (r : ℤ) :
      density A r = factorAt k r * density C r := by
    by_cases hk : k.Prime
    · have : Fact k.Prime := ⟨hk⟩
      let e := (ZMod.chineseRemainder (hc hk)).toEquiv
      have hr : e (r : ZMod (k*m)) = ((r : ZMod k), (r : ZMod m)) := by
        exact map_intCast (ZMod.chineseRemainder (hc hk)) r
      unfold factorAt
      rw [if_pos hk, ← prime_density k r]
      apply product_density e _ _ _ _ _ hr
      intro M
      have he (x : ZMod (k*m)) :
          e x = (rem (dvd_mul_right k m) x, rem (dvd_mul_left m k) x) := by
        rw [← ZMod.natCast_zmod_val x]
        change ZMod.chineseRemainder (hc hk) _ = _
        rw [map_natCast, map_natCast, map_natCast]
        rfl
      rw [split_snd e (fun x => congrArg Prod.snd (he x)),
        split_fst e (fun x => congrArg Prod.fst (he x)), h M]
      simp [nonsing, hk, and_comm]
    · obtain ⟨e, he⟩ := fiber_split (k := k) (m := m)
      let s : ℤ := (e (r : ZMod (k*m))).1.val
      have hr : e (r : ZMod (k*m)) = ((s : ZMod k), (r : ZMod m)) := by
        apply Prod.ext
        · simp [s]
        · simp only [he, map_intCast]
      unfold factorAt
      rw [if_neg hk, ← all_density k s]
      apply product_density e _ _ _ _ _ hr
      intro M
      rw [split_snd e he, h M]
      simp [hk]

  have change_bounds (n : ℕ) (hn : 2 ≤ n) (r : ℤ) :
      (1 - 1 / (n:ℝ)^2 ≤ factorAt (n+1) r) ∧
        (factorAt (n+1) r ≤ 1 + 1 / ((n:ℝ)^2-1)) := by
    have hh : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (n:ℝ)^2-1 := by nlinarith
    have h3 : (0 : ℝ) < ((n:ℝ)+1)^2-1 := by nlinarith
    have h4 : (0 : ℝ) < (n:ℝ)^2 := by nlinarith
    unfold factorAt
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    split
    · split
      · constructor
        · linarith [one_div_pos.mpr h3, one_div_pos.mpr h4]
        · exact add_le_add_right (one_div_le_one_div_of_le h2 (by nlinarith)) _
      · constructor
        · have hx : (n:ℝ)^2 ≤ (n:ℝ)*(((n:ℝ)+1)^2-1) := by
            nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) h4.le]
          linarith [one_div_le_one_div_of_le h4 hx]
        · linarith [one_div_pos.mpr h2,
            one_div_pos.mpr (mul_pos (show (0:ℝ) < n by linarith) h3)]
    · constructor <;> linarith [one_div_pos.mpr h2, one_div_pos.mpr h4]

  let width (n : ℕ) : ℝ := 1 - 1 / (n:ℝ)

  have width_pos {n : ℕ} (h : 2 ≤ n) : 0 < width n := by
    have hn : (1:ℝ) < n := by exact_mod_cast h
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < n)).mpr hn)

  have width_le (n : ℕ) : width n ≤ 1 := sub_le_self _ (by positivity)

  have width_step (d : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n)
      (hl : (1 - 1 / (n:ℝ)^2) * d n ≤ d (n+1))
      (hu : d (n+1) ≤ (1 + 1 / ((n:ℝ)^2-1)) * d n) :
      width n * d n ≤ width (n+1) * d (n+1) ∧
        d (n+1) / width (n+1) ≤ d n / width n := by
    have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (0 : ℝ) < (n:ℝ)^2-1 := by nlinarith
    have h3 : (0 : ℝ) < (n:ℝ)-1 := by linarith
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left hl (width_pos (by omega)).le)
      apply le_of_eq
      simp only [width, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · apply le_trans (div_le_div_of_nonneg_right hu (width_pos (by omega)).le)
      apply le_of_eq
      rw [div_eq_div_iff (width_pos (by omega)).ne' (width_pos hn).ne']
      simp only [width, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

  have limit_with_bounds (d : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
      (hnn : ∀ n, 0 ≤ d n)
      (step : ∀ n ≥ N,
        (1 - 1 / (n:ℝ)^2) * d n ≤ d (n+1) ∧
        d (n+1) ≤ (1 + 1 / ((n:ℝ)^2-1)) * d n) :
      ∃ C : ℝ, 0 ≤ C ∧ Tendsto d atTop (𝓝 C) ∧
        ∀ n ≥ N, width n * d n ≤ C ∧ C ≤ d n / width n := by
    let L := fun i : ℕ => width (i+N) * d (i+N)
    let U := fun i : ℕ => d (i+N) / width (i+N)
    have both (i : ℕ) : L i ≤ L (i+1) ∧ U (i+1) ≤ U i := by
      obtain ⟨hl, hu⟩ := step (i+N) (by omega)
      simpa only [L, U, Nat.add_right_comm i 1 N] using width_step d (i+N) (by omega) hl hu
    have hl : Monotone L := monotone_nat_of_le_succ (fun i => (both i).1)
    have hu : Antitone U := antitone_nat_of_succ_le (fun i => (both i).2)
    have side (i : ℕ) : L i ≤ U i := by
      refine le_trans (mul_le_of_le_one_left (hnn _) (width_le (i+N))) ?_
      exact le_div_self (hnn _) (width_pos (by omega)) (width_le _)
    have bound (i j : ℕ) : L i ≤ U j :=
      (hl (le_max_left i j)).trans ((side _).trans (hu (le_max_right i j)))
    have hb : BddAbove (Set.range L) := ⟨U 0, by rintro _ ⟨i,rfl⟩; exact bound i 0⟩
    let C := ⨆ i, L i
    have ht : Tendsto L atTop (𝓝 C) := tendsto_atTop_ciSup hl hb
    have hw : Tendsto width atTop (𝓝 1) := by
      unfold width
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    have hd : Tendsto d atTop (𝓝 C) := by
      apply (tendsto_add_atTop_iff_nat N).mp
      have hh := ht.div ((tendsto_add_atTop_iff_nat N).mpr hw) one_ne_zero
      rw [div_one] at hh
      apply hh.congr'
      exact Filter.Eventually.of_forall (fun i =>
        mul_div_cancel_left₀ (d (i+N)) (width_pos (by omega)).ne')
    refine ⟨C, ge_of_tendsto hd (Filter.Eventually.of_forall hnn), hd, ?_⟩
    intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm N i]
    exact ⟨le_ciSup hb i, ciSup_le (fun j => bound j i)⟩

  have density_pos {m : ℕ} [NeZero m] {A : Set (Mat m)} {r : ℤ}
      (h : ∃ M ∈ A, M.trace = (r : ZMod m)) : 0 < density A r := by
    obtain ⟨M, hM, ht⟩ := h
    have ha : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨M, hM⟩
    have hs : 0 < (slice A r).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨M, hM, ht⟩
    have hm := NeZero.pos m
    unfold density
    positivity

  have unit_reductions {m : ℕ} [NeZero m] (M : Mat m) :
      IsUnit M.det ↔ ∀ (p : ℕ), p.Prime → ∀ h : p ∣ m, (restrictM h M).det ≠ 0 := by
    constructor
    · intro hu p hp h
      have : Fact p.Prime := ⟨hp⟩
      change ((rem h).mapMatrix M).det ≠ 0
      rw [← RingHom.map_det]
      exact (hu.map (rem h)).ne_zero
    · intro h
      rw [← ZMod.natCast_zmod_val M.det, ZMod.isUnit_iff_coprime]
      apply Nat.coprime_of_dvd
      intro p hp hx hd
      apply h p hp hd
      change ((rem hd).mapMatrix M).det = 0
      rw [← RingHom.map_det, ← ZMod.natCast_zmod_val M.det, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hx

  have restrict_restrict {d m l : ℕ} [NeZero l] (hm : d ∣ m) (hl : m ∣ l) (M : Mat l) :
      restrictM hm (restrictM hl M) = restrictM (dvd_trans hm hl) M := by
    ext i j
    simp only [restrictM, Matrix.map_apply]
    rw [← ZMod.natCast_zmod_val (M i j), map_natCast, map_natCast, map_natCast]

  let regular (m : ℕ) : Set (Mat m) := {M | IsUnit M.det}

  have lift_regular (n : ℕ) :
      FullLift (k := n+1) (regular n.factorial) (regular (n+1).factorial) := by
    have : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
    have : NeZero ((n+1)*n.factorial) := ⟨Nat.factorial_ne_zero (n+1)⟩
    intro M
    change IsUnit M.det ↔ IsUnit (restrictM (dvd_mul_left n.factorial (n+1)) M).det ∧ _
    rw [unit_reductions, unit_reductions]
    constructor
    · intro h
      constructor
      · intro p hp hd
        rw [restrict_restrict]
        exact h p hp _
      · intro hp
        exact h (n+1) hp _
    · rintro ⟨ha,hb⟩ p hp hd
      have hle : p ≤ n+1 := hp.dvd_factorial.mp hd
      by_cases h : p = n+1
      · subst p
        exact hb hp
      · have h' := ha p hp (hp.dvd_factorial.mpr (by omega))
        rw [restrict_restrict] at h'
        exact h'

  let Vec (m : ℕ) := Fin 2 → ZMod m
  let Coord (E : WeierstrassCurve ℚ) (m : ℕ) := torsion E m ≃+ Vec m
  let Gal := Field.absoluteGaloisGroup ℚ

  let matOf {m : ℕ} (f : Vec m →+ Vec m) : Mat m :=
    LinearMap.toMatrix' (f.toZModLinearMap m)

  have matOf_apply {m : ℕ} (f : Vec m →+ Vec m) (x : Vec m) : (matOf f).mulVec x = f x :=
    LinearMap.toMatrix'_mulVec _ x

  have action_add {m : ℕ} (g : Gal) (P Q : torsion E m) :
      torsionAction g (P + Q) = torsionAction g P + torsionAction g Q := by
    apply Subtype.ext
    exact map_add (pointAction E g) P.val Q.val

  have action_one {m : ℕ} (P : torsion E m) : torsionAction 1 P = P := by
    classical
    apply Subtype.ext
    exact WeierstrassCurve.Affine.Point.map_id (W' := E.toAffine) P.val

  have action_mul {m : ℕ} (g h : Gal) (P : torsion E m) :
      torsionAction (g*h) P = torsionAction g (torsionAction h P) := by
    classical
    apply Subtype.ext
    let G : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := g
    let H : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := h
    exact (WeierstrassCurve.Affine.Point.map_map (W' := E.toAffine)
      H.toAlgHom G.toAlgHom P.val).symm

  let repMat {m : ℕ} (c : Coord E m) (g : Gal) : Mat m :=
    matOf (AddMonoidHom.mk' (fun x => c (torsionAction g (c.symm x)))
      (by intro x y; rw [map_add, action_add, map_add]))

  have repMat_apply {m : ℕ} (c : Coord E m) (g : Gal) (P : torsion E m) :
      (repMat c g).mulVec (c P) = c (torsionAction g P) := by
    unfold repMat
    rw [matOf_apply]
    change c (torsionAction g (c.symm (c P))) = _
    rw [c.symm_apply_apply]

  let representation {m : ℕ} (c : Coord E m) : Gal →* Mat m := {
    toFun := repMat c
    map_one' := by
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨P,rfl⟩ := c.surjective x
      rw [repMat_apply, action_one, Matrix.one_mulVec]
    map_mul' g h := by
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨P,rfl⟩ := c.surjective x
      rw [← Matrix.mulVec_mulVec, repMat_apply, repMat_apply, repMat_apply, action_mul]

  }
  have image_range {m : ℕ} (c : Coord E m) : galoisImage c = Set.range (representation c) := by
    ext M
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨g, Matrix.mulVec_injective ?_⟩
      funext x
      obtain ⟨P,rfl⟩ := c.surjective x
      exact (repMat_apply c g P).trans (hg P)
    · rintro ⟨g,rfl⟩
      exact ⟨g, fun P => (repMat_apply c g P).symm⟩

  have image_units {m : ℕ} (c : Coord E m) :
      galoisImage c = Units.val '' ((representation c).toHomUnits.range : Set (Mat m)ˣ) := by
    rw [image_range]
    ext M
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨(representation c).toHomUnits g, ⟨g,rfl⟩, rfl⟩
    · rintro ⟨u, ⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩

  have image_regular {m : ℕ} (c : Coord E m) : galoisImage c ⊆ regular m := by
    rw [image_units]
    rintro M ⟨u,_,rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit

  have index_integral {m : ℕ} (c : Coord E m) :
      (galoisImage c).ncard ∣ (regular m).ncard := by
    have he : regular m = Units.val '' (Set.univ : Set (Mat m)ˣ) := by
      ext M
      change IsUnit M.det ↔ ∃ u : (Mat m)ˣ, u ∈ Set.univ ∧ (u : Mat m) = M
      rw [← Matrix.isUnit_iff_isUnit_det]
      simp only [Set.mem_univ, true_and]
      rfl
    rw [he, image_units, Set.ncard_image_of_injective _ Units.val_injective,
      Set.ncard_image_of_injective _ Units.val_injective, Set.ncard_univ, ← Nat.card_coe_set_eq]
    exact Subgroup.card_subgroup_dvd_card _

  have change_vec {m : ℕ} (c d : Coord E m) :
      ∃ B : Mat m, ∀ P : torsion E m, B.mulVec (c P) = d P := by
    refine ⟨matOf (c.symm.trans d).toAddMonoidHom, ?_⟩
    intro P
    rw [matOf_apply]
    exact congrArg d (c.symm_apply_apply _)

  /- Choice of additive coordinates changes the image by conjugation. -/
  have invariant {m : ℕ} (c d : Coord E m) (r : ℤ) :
      (galoisImage c).ncard = (galoisImage d).ncard ∧
      density (galoisImage c) r = density (galoisImage d) r := by
    obtain ⟨B,hB⟩ := change_vec c d
    obtain ⟨D,hD⟩ := change_vec d c
    have hd : D * B = 1 := by
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨P,rfl⟩ := c.surjective x
      rw [← Matrix.mulVec_mulVec, hB, hD, Matrix.one_mulVec]
    let T := fun M : Mat m => B * M * D
    have hinj : Function.Injective T := by
      apply Function.LeftInverse.injective (g := fun M : Mat m => D * M * B)
      intro M
      simp only [T, ← mul_assoc, hd, one_mul]
      rw [mul_assoc, hd, mul_one]
    have htrace (M : Mat m) : (T M).trace = M.trace := by
      unfold T
      rw [Matrix.trace_mul_comm, ← mul_assoc, hd, one_mul]
    have he (g : Gal) : T (repMat c g) = repMat d g := by
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨P,rfl⟩ := d.surjective x
      rw [show T (repMat c g) = B * repMat c g * D from rfl, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hD, repMat_apply, hB, repMat_apply]
    have hG : T '' galoisImage c = galoisImage d := by
      rw [image_range, image_range]
      ext M
      constructor
      · rintro ⟨M, ⟨g,rfl⟩,rfl⟩
        exact ⟨g,(he g).symm⟩
      · rintro ⟨g,rfl⟩
        exact ⟨repMat c g, ⟨g,rfl⟩, he g⟩
    have ht : T '' slice (galoisImage c) r = slice (galoisImage d) r := by
      rw [← hG]
      ext M
      constructor
      · rintro ⟨M,⟨h,h'⟩,rfl⟩
        exact ⟨⟨M,h,rfl⟩,(htrace _).trans h'⟩
      · rintro ⟨⟨M,h,rfl⟩,h'⟩
        exact ⟨M,⟨h,(htrace _).symm.trans h'⟩,rfl⟩
    have h1 := (Set.ncard_image_of_injective (galoisImage c) hinj).symm.trans (congrArg Set.ncard hG)
    have h2 := (Set.ncard_image_of_injective _ hinj).symm.trans (congrArg Set.ncard ht)
    exact ⟨h1, by unfold density; rw [h1,h2]⟩

  let scale (k m : ℕ) (P : torsion E (k*m)) : torsion E m :=
    ⟨k • P.val, by
      change m • k • P.val = 0
      rw [← mul_smul, Nat.mul_comm]
      exact P.property⟩

  have scale_action {k m : ℕ} (g : Gal) (P : torsion E (k*m)) :
      scale k m (torsionAction g P) = torsionAction g (scale k m P) := by
    apply Subtype.ext
    change k • pointAction E g P.val = pointAction E g (k • P.val)
    rw [map_nsmul]

  have scalar_iff {k m : ℕ} [NeZero k] [NeZero m] (x : ZMod (k*m)) :
      rem (dvd_mul_left m k) x = 0 ↔ k • x = 0 := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => Nat.mul_dvd_mul_left _ h, Nat.dvd_of_mul_dvd_mul_left (NeZero.pos _)⟩

  have reduction_iff {k m : ℕ} [NeZero k] [NeZero m] (c : Coord E (k*m)) (P Q : torsion E (k*m)) :
      rem (dvd_mul_left m k) ∘ c P = rem (dvd_mul_left m k) ∘ c Q ↔
        scale k m P = scale k m Q := by
    have he (x y : ZMod (k*m)) :
        rem (dvd_mul_left m k) x = rem (dvd_mul_left m k) y ↔ k • x = k • y := by
      rw [← sub_eq_zero, ← map_sub, scalar_iff, smul_sub, sub_eq_zero]
    have h : rem (dvd_mul_left m k) ∘ c P = rem (dvd_mul_left m k) ∘ c Q ↔
        k • c P = k • c Q := by
      rw [funext_iff, funext_iff]
      exact forall_congr' (fun i => he _ _)
    rw [h, ← map_nsmul, ← map_nsmul, c.injective.eq_iff]
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rfl

  have preimage_scalar {k m : ℕ} [NeZero k] [NeZero m] (x : ZMod (k*m)) (hx : m • x = 0) :
      ∃ y : ZMod (k*m), k • y = x := by
    rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨y,hy⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos m) ((Nat.mul_comm m k).dvd.trans hx)
    exact ⟨↑y, by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]⟩

  have scale_onto {k m : ℕ} [NeZero k] [NeZero m] (c : Coord E (k*m)) :
      Function.Surjective (scale k m) := by
    intro Q
    have hQ : m • Q.val = 0 := Q.property
    let R : torsion E (k*m) := ⟨Q.val, by
      change (k*m) • Q.val = 0
      rw [mul_smul,hQ]
      exact map_zero (nsmulAddMonoidHom k : GeometricPoints E →+ GeometricPoints E)⟩
    have hz : m • c R = 0 := by
      rw [← map_nsmul]
      exact (congrArg c (show m • R = 0 from Subtype.ext hQ)).trans (map_zero c)
    choose x hx using (fun i => preimage_scalar (c R i) (congrFun hz i))
    obtain ⟨P,rfl⟩ := c.surjective x
    have hv : k • P = R := c.injective ((map_nsmul c _ _).trans (funext hx))
    exact ⟨P, Subtype.ext (congrArg (fun q : torsion E (k*m) => q.val) hv)⟩

  /- Descend any coordinates at k*m to level m through multiplication
  by k on the elliptic curve. No compatibility hypothesis is needed. -/
  have descent {k m : ℕ} [NeZero k] [NeZero m] (c : Coord E (k*m)) :
      ∃ d : Coord E m, ∀ M ∈ galoisImage c,
        restrictM (dvd_mul_left m k) M ∈ galoisImage d := by
    let f := rem (dvd_mul_left m k)
    have he : Function.Surjective (fun P => f ∘ c P) := by
      intro x
      choose y hy using (fun i => (ZMod.castHom_surjective (dvd_mul_left m k)) (x i))
      obtain ⟨P,hP⟩ := c.surjective y
      exact ⟨P,by change f ∘ c P = x; rw [hP]; exact funext hy⟩
    have hex (x : Vec m) : ∃ P, f ∘ c P = x := he x
    choose L hL using hex
    let u := fun x => scale k m (L x)
    have hu (P) : u (f ∘ c P) = scale k m P :=
      (reduction_iff c _ _).mp (hL _)
    have hb : Function.Bijective u := by
      constructor
      · intro x y heq
        simpa only [hL] using (show f ∘ c (L x) = f ∘ c (L y) from
          (reduction_iff c _ _).mpr heq)
      · intro Q
        obtain ⟨P,rfl⟩ := scale_onto c Q
        exact ⟨_,hu P⟩
    let e := Equiv.ofBijective u hb
    have hadd (x y : Vec m) : e (x+y) = e x + e y := by
      obtain ⟨P,rfl⟩ := he x
      obtain ⟨Q,rfl⟩ := he y
      change u _ = u _ + u _
      have ha : f ∘ c P + f ∘ c Q = f ∘ c (P+Q) := by
        rw [map_add c]
        funext i
        exact (map_add f (c P i) (c Q i)).symm
      rw [ha, hu, hu, hu]
      apply Subtype.ext
      exact smul_add k P.val Q.val
    let d := (AddEquiv.mk' e hadd).symm
    have hd (P) : d (scale k m P) = f ∘ c P := by
      change e.symm _ = _
      exact e.symm_apply_eq.mpr (hu P).symm
    refine ⟨d, ?_⟩
    rintro M ⟨g,hg⟩
    refine ⟨g, ?_⟩
    intro Q
    obtain ⟨x,rfl⟩ := hb.surjective Q
    obtain ⟨P,rfl⟩ := he x
    rw [hu, ← scale_action, hd, hd, hg]
    exact funext (fun i => f.map_mulVec _ _ i)

  let indexOf {m : ℕ} (c : Coord E m) : ℕ :=
    (regular m).ncard / (galoisImage c).ncard

  have card_index {m : ℕ} (c : Coord E m) :
      (galoisImage c).ncard * indexOf c = (regular m).ncard :=
    Nat.mul_div_cancel' (index_integral c)

  have regular_pos (m : ℕ) [NeZero m] : 0 < (regular m).ncard := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    exact ⟨1,by change IsUnit (1 : Mat m).det; rw [Matrix.det_one]; exact isUnit_one⟩

  have index_pos {m : ℕ} [NeZero m] (c : Coord E m) : 0 < indexOf c :=
    Nat.pos_of_ne_zero (fun hz => by
      have h := card_index c
      rw [hz,mul_zero] at h
      exact (regular_pos m).ne h)

  /- The number of choices of a lift is independent of the lower image. -/
  have lift_card {k m : ℕ} [NeZero k] [NeZero m] (hc : k.Prime → Nat.Coprime k m) :
      ∃ a : ℕ, ∀ (C : Set (Mat m)) (A : Set (Mat (k*m))), FullLift (k := k) C A →
        A.ncard = a * C.ncard := by
    by_cases hk : k.Prime
    · let e := (ZMod.chineseRemainder (hc hk)).toEquiv
      refine ⟨(nonsing k).ncard,?_⟩
      intro C A h
      apply product_count (splitM e)
      intro M
      have he (x : ZMod (k*m)) :
          e x = (rem (dvd_mul_right k m) x, rem (dvd_mul_left m k) x) := by
        rw [← ZMod.natCast_zmod_val x]
        change ZMod.chineseRemainder (hc hk) _ = _
        rw [map_natCast, map_natCast, map_natCast]
        rfl
      rw [split_snd e (fun x => congrArg Prod.snd (he x)),
        split_fst e (fun x => congrArg Prod.fst (he x)), h M]
      simp [nonsing, hk, and_comm]
    · obtain ⟨e, he⟩ := fiber_split (k := k) (m := m)
      refine ⟨(Set.univ : Set (Mat k)).ncard,?_⟩
      intro C A h
      apply product_count (splitM e)
      intro M
      rw [split_snd e he, h M]
      simp [hk]

  have step_index (n : ℕ) (c : Coord E ((n+1)*n.factorial)) (d : Coord E n.factorial)
      (h : ∀ M ∈ galoisImage c, restrictM (dvd_mul_left n.factorial (n+1)) M ∈ galoisImage d) :
      indexOf d ≤ indexOf c ∧
        (indexOf d = indexOf c → FullLift (k := n+1) (galoisImage d) (galoisImage c)) := by
    have : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
    let S := {M : Mat ((n+1)*n.factorial) |
      restrictM (dvd_mul_left n.factorial (n+1)) M ∈ galoisImage d ∧
        ((n+1).Prime → (restrictM (dvd_mul_right (n+1) n.factorial) M).det ≠ 0)}
    have hs : FullLift (k := n+1) (galoisImage d) S := fun _ => Iff.rfl
    have hi : galoisImage c ⊆ S := by
      intro M hM
      exact ⟨h M hM, ((lift_regular n M).mp (image_regular c hM)).2⟩
    obtain ⟨a,ha⟩ := lift_card (k := n+1) (m := n.factorial)
      (fun hp => hp.coprime_factorial_of_lt (by omega))
    have he : S.ncard * indexOf d = (galoisImage c).ncard * indexOf c := by
      rw [ha _ _ hs, mul_assoc, card_index, card_index]
      exact (ha _ _ (lift_regular n)).symm
    have hp : 0 < (galoisImage c).ncard := by
      rw [image_range]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,1,rfl⟩
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      exact (Nat.mul_le_mul_right _ (Set.ncard_le_ncard hi)).trans_eq he
    · intro hx
      rw [hx] at he
      have hh := Nat.eq_of_mul_eq_mul_right (index_pos c) he
      rw [Set.eq_of_subset_of_ncard_le hi hh.le]
      exact hs

  /- One cofinal bounded-index subsequence, with no transition maps supplied. -/
  let OpenImage (E : WeierstrassCurve ℚ) : Prop :=
    ∃ B : ℕ, ∃ᶠ n : ℕ in atTop, ∃ c : Coord E n.factorial,
      (regular n.factorial).ncard ≤ (galoisImage c).ncard * B

  let SystemOfCoords (E : WeierstrassCurve ℚ) := ∀ n : ℕ, Coord E n.factorial

  have coordinates_exist (h : OpenImage E) : Nonempty (SystemOfCoords E) := by
    obtain ⟨B,hB⟩ := h
    have hc (n : ℕ) : Nonempty (Coord E n.factorial) := by
      obtain ⟨j, ⟨c,_⟩, hj⟩ := (hB.and_eventually (eventually_ge_atTop n)).exists
      obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hj
      rw [Nat.mul_comm] at hk
      have : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
      have : NeZero k := ⟨fun hz => by
        rw [hz,zero_mul] at hk
        exact Nat.factorial_ne_zero _ hk⟩
      have c' : Coord E (k*n.factorial) := hk ▸ c
      obtain ⟨d,_⟩ := descent c'
      exact ⟨d⟩
    exact ⟨fun n => Classical.choice (hc n)⟩

  have step (x : SystemOfCoords E) (n : ℕ) :
      indexOf (x n) ≤ indexOf (x (n+1)) ∧
        (indexOf (x n) = indexOf (x (n+1)) → ∀ r : ℤ,
          traceDensity (x (n+1)) r = factorAt (n+1) r * traceDensity (x n) r) := by
    have : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
    obtain ⟨d,hd⟩ := descent (k := n+1) (m := n.factorial) (x (n+1))
    have hi : indexOf d = indexOf (x n) := by
      unfold indexOf
      rw [(invariant d (x n) 0).1]
    obtain ⟨h1,h2⟩ := step_index n (x (n+1)) d hd
    refine ⟨hi.symm.trans_le h1, ?_⟩
    intro he r
    have hh := full_lift_density (k := n+1) (galoisImage d) (galoisImage (x (n+1)))
      (h2 (hi.trans he)) (fun hp => hp.coprime_factorial_of_lt (by omega)) r
    rw [(invariant d (x n) r).2] at hh
    exact hh

  have stabilization (h : OpenImage E) (x : SystemOfCoords E) :
      ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ r : ℤ,
        traceDensity (x (n+1)) r = factorAt (n+1) r * traceDensity (x n) r := by
    let f := fun n => indexOf (x n)
    have hm : Monotone f := monotone_nat_of_le_succ (fun n => (step x n).1)
    obtain ⟨B,hB⟩ := h
    have hb : BddAbove (Set.range f) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,⟨d,hd⟩,hj⟩ := (hB.and_eventually (eventually_ge_atTop i)).exists
      have : NeZero j.factorial := ⟨Nat.factorial_ne_zero _⟩
      have hp : 0 < (galoisImage (x j)).ncard := by
        rw [image_range]
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,1,rfl⟩
      apply (hm hj).trans
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [show f j = indexOf (x j) from rfl, card_index, (invariant (x j) d 0).1]
      exact hd
    obtain ⟨i,hi⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
    refine ⟨max i 2, le_max_right _ _, ?_⟩
    intro n hn
    apply (step x n).2
    apply (hm (Nat.le_succ n)).antisymm
    exact (le_csSup hb (Set.mem_range_self (n+1))).trans
      (hi.symm.trans_le (hm ((le_max_left _ _).trans hn)))

  have estimate (h : OpenImage E) (x : SystemOfCoords E) :
      ∃ N : ℕ, 2 ≤ N ∧ ∀ r : ℤ, ∃ C : ℝ, 0 ≤ C ∧
        Tendsto (fun n => traceDensity (x n) r) atTop (𝓝 C) ∧
        ∀ n ≥ N, ∀ c : Coord E n.factorial,
          (width n * traceDensity c r ≤ C ∧ C ≤ traceDensity c r / width n) ∧
          (0 < C ↔ ∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)) := by
    obtain ⟨N,hN,hs⟩ := stabilization h x
    refine ⟨N,hN,?_⟩
    intro r
    let d := fun n => traceDensity (x n) r
    have hnn (n : ℕ) : 0 ≤ d n := by unfold d traceDensity; dsimp; positivity
    have hstep (n : ℕ) (hn : N ≤ n) :
        (1 - 1 / (n:ℝ)^2) * d n ≤ d (n+1) ∧
        d (n+1) ≤ (1 + 1 / ((n:ℝ)^2-1)) * d n := by
      have bd := change_bounds n (hN.trans hn) r
      have he := hs n hn r
      exact ⟨(mul_le_mul_of_nonneg_right bd.1 (hnn n)).trans_eq he.symm,
        he.trans_le (mul_le_mul_of_nonneg_right bd.2 (hnn n))⟩
    obtain ⟨C,hC,ht,hb⟩ := limit_with_bounds d N hN hnn hstep
    refine ⟨C,hC,ht,?_⟩
    intro n hn c
    have he : d n = traceDensity c r := (invariant (x n) c r).2
    have hbc := hb n hn
    rw [he] at hbc
    refine ⟨hbc,?_⟩
    constructor
    · intro hc
      by_contra hx
      have hz : slice (galoisImage c) r = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        exact fun M hy => hx ⟨M,hy.1,hy.2⟩
      have hzero : traceDensity c r = 0 := by
        change density (galoisImage c) r = 0
        simp [density,hz]
      exact hc.not_ge (by simpa only [hzero,zero_div] using hbc.2)
    · intro hx
      have : NeZero n.factorial := ⟨Nat.factorial_ne_zero _⟩
      exact lt_of_lt_of_le (mul_pos (width_pos (hN.trans hn)) (density_pos hx)) hbc.1
  obtain ⟨x⟩ := coordinates_exist hOpen
  exact ⟨x, estimate hOpen x⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem horizontal {α : Type} (S₀ : Set α) (s : α → ℝ) (D : ℕ → ℝ) (L : ℝ)
    (hL : 0 < L) (hD : Tendsto D atTop (𝓝 L)) (hgrid :
      ∃ᶠ n : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
        let t := (1 + 1 / (n:ℝ))^i
        let g := fun u : ℝ =>
          ({v ∈ S₀ | s v ≤ (max u 1)^2}.ncard : ℝ) * Real.log ((max u 1)^2)
        let z := 2 * (∫ u in (0:ℝ)..t, g u) / t^2
        (1 - 2 / (n:ℝ)) * D n ≤ z ∧ z ≤ (1 + 2 / (n:ℝ)) * D n) :
    Tendsto (fun t => ({v ∈ S₀ | s v ≤ t}.ncard : ℝ) * Real.log t / Real.sqrt t)
      atTop (𝓝 L) := by
  let smoothed (f : ℝ → ℝ) (x : ℝ) : ℝ :=
    2 * (∫ u in (0:ℝ)..x, f u) / x^2

  let slope (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
    (∫ u in a*x..b*x, f u) / ((b-a) * x^2)

  have slope_limit {f : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
      (ht : Tendsto (smoothed f) atTop (𝓝 C)) {a b : ℝ}
      (ha : 0 < a) (hab : a < b) :
      Tendsto (slope f a b) atTop (𝓝 (C * (a+b)/2)) := by
    have hb : 0 < b := ha.trans hab
    have hp (s : ℝ) (hs : 0 < s) : Tendsto (fun x => smoothed f (s*x)) atTop (𝓝 C) :=
      ht.comp (tendsto_id.const_mul_atTop hs)
    have he : C * (a+b)/2 = (b^2*C - a^2*C) / (2*(b-a)) := by
      have hg : 0 < b-a := sub_pos.mpr hab
      field_simp
      ring
    rw [he]
    have h := (((hp b hb).const_mul (b^2)).sub
      ((hp a ha).const_mul (a^2))).div_const (2*(b-a))
    apply h.congr'
    have hi (s : ℝ) (hs : 0 < s) : ∀ᶠ x in atTop, IntervalIntegrable f volume 0 (s*x) := by
      filter_upwards [(hp s hs).eventually_const_lt hc] with x hx
      apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
      intro hz
      simp [smoothed,hz] at hx
    filter_upwards [hi a ha, hi b hb, eventually_gt_atTop 0] with x hx hy hx0
    have hsub : (∫ u in a*x..b*x, f u) =
        (∫ u in (0:ℝ)..b*x, f u) - (∫ u in (0:ℝ)..a*x, f u) := by
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hx (hx.symm.trans hy))
    simp only [slope, smoothed, hsub]
    have hg : 0 < b-a := sub_pos.mpr hab
    field_simp

  have unsmooth {f : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
      (hf : Monotone f) (ht : Tendsto (smoothed f) atTop (𝓝 C)) :
      Tendsto (fun x => f x / x) atTop (𝓝 C) := by
    have hlin : Tendsto (fun a : ℝ => C * (a+1) / 2) (𝓝 1) (𝓝 C) := by
      have hh : Tendsto (fun a : ℝ => C * (a+1) / 2) (𝓝 1) (𝓝 (C * (1+1)/2)) := by
        exact ((tendsto_id.add_const 1).const_mul C).div_const 2
      rw [show C * (1+1) / 2 = C by ring] at hh
      exact hh
    rw [tendsto_order]
    constructor
    · intro l hl
      have hlim := hlin.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      obtain ⟨a, hlt, ha, ha1⟩ :=
        ((hlim.eventually_const_lt hl).and
          (((eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
            (show ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 from self_mem_nhdsWithin))).exists
      filter_upwards [(slope_limit hc ht ha ha1).eventually_const_lt hlt, eventually_gt_atTop 0]
        with x hx hx0
      apply hx.trans_le
      have hax : a*x ≤ 1*x := by gcongr
      have h := intervalIntegral.integral_mono_on (μ := volume) hax hf.intervalIntegrable
        (intervalIntegrable_const (c := f x)) (fun u hu => hf (by simpa using hu.2))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      unfold slope
      rw [div_le_div_iff₀ (by have := sub_pos.mpr ha1; positivity) hx0]
      exact (mul_le_mul_of_nonneg_right h hx0.le).trans_eq (by ring)
    · intro l hl
      have hlim := hlin.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      obtain ⟨b, hlt, hb⟩ :=
        ((hlim.eventually_lt_const hl).and
          (show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin)).exists
      rw [add_comm b] at hlt
      filter_upwards [(slope_limit hc ht zero_lt_one hb).eventually_lt_const hlt, eventually_gt_atTop 0]
        with x hx hx0
      apply lt_of_le_of_lt _ hx
      have hbx : 1*x ≤ b*x := by gcongr
      have h := intervalIntegral.integral_mono_on (μ := volume) hbx
        (intervalIntegrable_const (c := f x)) hf.intervalIntegrable (fun u hu => hf (by simpa using hu.1))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      unfold slope
      rw [div_le_div_iff₀ hx0 (by have := sub_pos.mpr hb; positivity)]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h hx0.le)

  let count {ι : Type} (S : Set ι) (size : ι → ℝ) (x : ℝ) : ℝ :=
    ({v ∈ S | size v ≤ x}.ncard : ℝ)

  let weight {ι : Type} (S : Set ι) (size : ι → ℝ) (u : ℝ) : ℝ :=
    count S size ((max u 1)^2) * Real.log ((max u 1)^2)

  have bounded_sections {ι : Type} (S : Set ι) (size : ι → ℝ) {C : ℝ} (hc : 0 < C)
      (ht : Tendsto (smoothed (weight S size)) atTop (𝓝 C)) (t : ℝ) :
      {v ∈ S | size v ≤ t}.Finite := by
    have hp := slope_limit hc ht zero_lt_one (show (1:ℝ) < 2 by norm_num)
    have he := hp.eventually_const_lt (show 0 < C * (1+2)/2 by positivity)
    obtain ⟨x, hx, hx1, hxt⟩ :=
      (he.and ((eventually_ge_atTop 1).and (eventually_ge_atTop t))).exists
    by_contra hn
    have hz : (∫ u in (1:ℝ)*x..2*x, weight S size u) = ∫ _ in (1:ℝ)*x..2*x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by linarith : 1*x ≤ 2*x)]
      intro u hu
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have htu : t ≤ u^2 := by nlinarith [hu.1]
      have hcard : {v ∈ S | size v ≤ u^2}.ncard = 0 := by
        by_contra h
        exact hn ((Set.finite_of_ncard_ne_zero h).subset (fun v hv => ⟨hv.1, hv.2.trans htu⟩))
      simp [weight, count, max_eq_left hu1, hcard]
    unfold slope at hx
    rw [hz] at hx
    simp at hx

  have transfer {ι : Type} (S : Set ι) (size : ι → ℝ) {C : ℝ} (hc : 0 < C)
      (ht : Tendsto (smoothed (weight S size)) atTop (𝓝 C)) :
      Tendsto (fun x => count S size x * Real.log x / Real.sqrt x) atTop (𝓝 C) := by
    have hm : Monotone (weight S size) := by
      intro x y hxy
      have hx : 1 ≤ (max x 1)^2 := by nlinarith [le_max_right x (1:ℝ)]
      have hy : (max x 1)^2 ≤ (max y 1)^2 := by gcongr
      have hcount : count S size ((max x 1)^2) ≤ count S size ((max y 1)^2) := by
        unfold count
        exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun v hv => ⟨hv.1, hv.2.trans hy⟩)
          (bounded_sections S size hc ht _))
      exact mul_le_mul hcount (Real.log_le_log (by linarith) hy)
        (Real.log_nonneg hx) (by unfold count; positivity)
    apply ((unsmooth hc hm ht).comp Real.tendsto_sqrt_atTop).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hy : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    simp only [Function.comp_apply, weight, max_eq_left hy, Real.sq_sqrt (by linarith : 0 ≤ x)]

  have interpolate {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {q a b : ℝ} (hq : 1 < q) (ha : 0 < a)
      (h : ∀ᶠ i : ℕ in atTop, a ≤ smoothed f (q^i) ∧ smoothed f (q^i) ≤ b) :
      ∀ᶠ t : ℝ in atTop, a / q^2 ≤ smoothed f t ∧ smoothed f t ≤ b * q^2 := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    have hq0 : 0 < q := by linarith
    filter_upwards [eventually_ge_atTop (q^N), eventually_ge_atTop 1] with t ht ht1
    obtain ⟨i,hi,hj⟩ := exists_nat_pow_near ht1 hq
    have hle : N ≤ i := by
      by_contra! hlt
      exact hj.not_ge ((pow_le_pow_right₀ hq.le hlt).trans ht)
    let x := q^i
    let y := q^(i+1)
    have hx : 0 < x := by unfold x; positivity
    have hy : 0 < y := by unfold y; positivity
    have ht0 : 0 < t := by linarith
    have hxt : x ≤ t := hi
    have hty : t ≤ y := hj.le
    have hxy : y = x*q := pow_succ _ _
    have hay : a ≤ smoothed f y := (hN (i+1) (by omega)).1
    have hb : 0 < b := (ha.trans_le hay).trans_le (hN (i+1) (by omega)).2
    have hiy : IntervalIntegrable f volume 0 y := by
      apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
      intro hz
      simp [smoothed,hz] at hay
      exact ha.not_ge hay
    have hit : IntervalIntegrable f volume 0 t :=
      hiy.mono_set (by
        rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le hy.le]
        exact Set.Icc_subset_Icc_right hty)
    have hlow : a * x^2 ≤ 2 * ∫ u in (0:ℝ)..x, f u :=
      (le_div_iff₀ (by positivity : 0 < x^2)).mp (hN i hle).1
    have hupp : 2 * (∫ u in (0:ℝ)..y, f u) ≤ b * y^2 :=
      (div_le_iff₀ (by positivity : 0 < y^2)).mp (hN (i+1) (by omega)).2
    constructor
    · unfold smoothed
      rw [le_div_iff₀ (by positivity : 0 < t^2)]
      calc
        _ ≤ a / q^2 * y^2 := by gcongr
        _ = a * x^2 := by rw [hxy]; field_simp
        _ ≤ _ := hlow
        _ ≤ _ := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
          le_rfl hx.le hxt (Eventually.of_forall hf) hit) zero_le_two
    · unfold smoothed
      rw [div_le_iff₀ (by positivity : 0 < t^2)]
      calc
        _ ≤ 2 * (∫ u in (0:ℝ)..y, f u) := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval le_rfl ht0.le hty
            (Eventually.of_forall hf) hiy) zero_le_two
        _ ≤ _ := hupp
        _ = b * q^2 * x^2 := by rw [hxy]; ring
        _ ≤ _ := by gcongr

  let ratio (n : ℕ) : ℝ := 1 + 1 / (n:ℝ)

  /- Bounds need only hold on the geometric grid with ratio 1 + 1/n. -/
  let Sampled (d : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
    ∃ᶠ n : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      (1 - 2 / (n:ℝ)) * d n ≤ smoothed f ((ratio n)^i) ∧
      smoothed f ((ratio n)^i) ≤ (1 + 2 / (n:ℝ)) * d n

  have grid_limit (d : ℕ → ℝ) (f : ℝ → ℝ) (C : ℝ) (hc : 0 < C) (hf : ∀ t, 0 ≤ f t)
      (h : Tendsto d atTop (𝓝 C)) (hB : Sampled d f) :
      Tendsto (smoothed f) atTop (𝓝 C) := by
    have hz : Tendsto (fun n : ℕ => 2 / (n:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul (2:ℝ)
    let a := fun n : ℕ => (1 - 2 / (n:ℝ)) * d n
    let b := fun n : ℕ => (1 + 2 / (n:ℝ)) * d n
    have ha : Tendsto a atTop (𝓝 C) := by
      simpa only [sub_zero,one_mul] using ((tendsto_const_nhds (x := (1:ℝ))).sub hz).mul h
    have hb : Tendsto b atTop (𝓝 C) := by
      simpa only [add_zero,one_mul] using ((tendsto_const_nhds (x := (1:ℝ))).add hz).mul h
    have hr : Tendsto ratio atTop (𝓝 1) := by
      simpa only [add_zero] using!
        (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    have hl : Tendsto (fun n => a n / (ratio n)^2) atTop (𝓝 C) := by
      simpa only [one_pow, div_one] using! ha.div (hr.pow 2) (by norm_num)
    have hu : Tendsto (fun n => b n * (ratio n)^2) atTop (𝓝 C) := by
      simpa only [one_pow, mul_one] using hb.mul (hr.pow 2)
    have hq : ∀ᶠ n : ℕ in atTop, 1 < ratio n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact lt_add_of_pos_right _ (by positivity)
    have hi : ∃ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in atTop,
        a n / (ratio n)^2 ≤ smoothed f t ∧ smoothed f t ≤ b n * (ratio n)^2 :=
      (hB.and_eventually (hq.and (ha.eventually_const_lt hc))).mono
        (fun _ hx => interpolate hf hx.2.1 hx.2.2 hx.1)
    rw [tendsto_order]
    constructor
    · intro l hlt
      obtain ⟨n,hg,hn⟩ := (hi.and_eventually (hl.eventually_const_lt hlt)).exists
      exact hg.mono (fun _ hx => hn.trans_le hx.1)
    · intro l hlt
      obtain ⟨n,hg,hn⟩ := (hi.and_eventually (hu.eventually_lt_const hlt)).exists
      exact hg.mono (fun _ hx => hx.2.trans_lt hn)

  have weight_nonneg {ι : Type} (S : Set ι) (size : ι → ℝ) (t : ℝ) :
      0 ≤ weight S size t := by
    apply mul_nonneg (by unfold count; positivity)
    exact Real.log_nonneg (by nlinarith [le_max_right t (1:ℝ)])
  exact transfer S₀ s hL (grid_limit D (weight S₀ s) L hL (weight_nonneg _ _) hD hgrid)


open Filter IsDedekindDomain NumberField OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

-- The two finite-case lemmas below are from the merged nonzero-trace reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/wpc-lang-trotter-conjecture.R1.H2.R1.lean#L15-L44 (via LTS Wiki)
private lemma finite_normalized_count {α : Type*} {S : Set α}
    (hS : S.Finite) (size : α → ℝ) :
    Tendsto (fun x : ℝ => ({a ∈ S | size a ≤ x}.ncard : ℝ) * Real.log x / Real.sqrt x)
      atTop (𝓝 0) := by
  have ratio : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have upper : Tendsto (fun x : ℝ => (S.ncard : ℝ) * (Real.log x / Real.sqrt x))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ratio
  refine squeeze_zero' ?_ ?_ upper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx))
      (Real.sqrt_nonneg x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg x))
    have hSubset : {a ∈ S | size a ≤ x} ⊆ S := fun _ h => h.1
    exact_mod_cast Set.ncard_le_ncard hSubset hS

/-- Only finitely many height-one primes contain a given nonzero modulus. -/
private lemma finite_places_dividing (m : ℕ) (hm : m ≠ 0) :
    {v : FinitePlace | (m : 𝓞 ℚ) ∈ v.asIdeal}.Finite := by
  let I := Ideal.span ({(m : 𝓞 ℚ)} : Set (𝓞 ℚ))
  have hI : I ≠ 0 := by
    change Ideal.span ({(m : 𝓞 ℚ)} : Set (𝓞 ℚ)) ≠ ⊥
    exact Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hm)
  simpa only [I, Ideal.dvd_span_singleton] using Ideal.finite_factors hI


/-- Cofinal bounded index, as given by Serre's open image theorem.
There is no requirement of compatibility between the coordinates. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∃ B : ℕ, ∃ᶠ n : ℕ in atTop,
      ∃ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
        {M : Matrix (Fin 2) (Fin 2) (ZMod n.factorial) | IsUnit M.det}.ncard ≤
          (galoisImage c).ncard * B

/-- Frobenius compatibility away from the modulus at arbitrarily large levels. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, ∃ᶠ n : ℕ in atTop, ∀ (c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (v : FinitePlace), v ∈ goodPlacesWithTrace E r →
      (n.factorial : 𝓞 ℚ) ∉ v.asIdeal →
      ∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)

/-- Horizontal distribution. For arbitrarily large *fixed* levels n
with a visible trace, estimate the integral on one geometric grid.
Each level may use its own threshold. No limiting constant appears. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, ∃ᶠ n : ℕ in atTop, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      (∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)) →
      ∀ᶠ i : ℕ in atTop,
        let d := (2 / Real.pi) * traceDensity c r
        let t := (1 + 1 / (n:ℝ))^i
        let g := fun u : ℝ =>
          ({v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ (max u 1)^2}.ncard : ℝ) *
            Real.log ((max u 1)^2)
        let z := 2 * (∫ u in (0:ℝ)..t, g u) / t^2
        (1 - 2 / (n:ℝ)) * d ≤ z ∧ z ≤ (1 + 2 / (n:ℝ)) * d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_lang_trotter_conjecture.main := by
  intro hS hF hB E _ hj r
  have hs := hS E hj
  obtain ⟨x,N,_,hN⟩ := vertical E hs
  obtain ⟨L,hL,hlim,test⟩ := hN r
  let C := (2 / Real.pi) * L
  have hc : 0 ≤ C := mul_nonneg (by positivity) hL
  have ht : Tendsto (fun n => (2 / Real.pi) * traceDensity (x n) r)
      atTop (𝓝 C) := hlim.const_mul _
  have finite : C = 0 → (goodPlacesWithTrace E r).Finite := by
    intro hz
    obtain ⟨n,hf,hn⟩ := ((hF E hj r).and_eventually (eventually_ge_atTop N)).exists
    refine (finite_places_dividing n.factorial (Nat.factorial_ne_zero _)).subset ?_
    intro v hv
    by_contra h
    have hh := hf (x n) v hv h
    have hpos : 0 < C := mul_pos (by positivity) ((test n hn (x n)).2.mpr hh)
    exact hpos.ne' hz
  refine ⟨x,C,hc,ht,?_,finite⟩
  rcases hc.eq_or_lt with h | h
  · rw [← h]
    exact finite_normalized_count (finite h.symm) (fun v => (residueSize v : ℝ))
  have hl : 0 < L := hL.lt_of_ne (by
    rintro he
    exact h.ne' (by simp [C, ← he]))
  apply horizontal (goodPlacesWithTrace E r) (fun v => (residueSize v : ℝ)) _ C h ht
  exact ((hB E hj r).and_eventually (eventually_ge_atTop N)).mono
    (fun n hn => hn.1 (x n) ((test n hn.2 (x n)).2.mp hl))

end OMA.R_wpc_lang_trotter_conjecture_R2

