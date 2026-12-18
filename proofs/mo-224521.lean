import OMAStatements.S_mo_224521
import Mathlib

open OMA.S_mo_224521

namespace ModProof

noncomputable def C (z : QComplex) : ℂ := ⟨z.re, z.im⟩

lemma add (z w : QComplex) : C (qcAdd z w) = C z + C w := by
  apply Complex.ext <;> simp [C, qcAdd]

lemma sub (z w : QComplex) : C (qcSub z w) = C z - C w := by
  apply Complex.ext <;> simp [C, qcSub]

lemma mul (z w : QComplex) : C (qcMul z w) = C z * C w := by
  apply Complex.ext <;> simp [C, qcMul]

lemma power (z : QComplex) (n : ℕ) : C (qcPow z n) = C z ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [C, qcPow, qcOne]
  | succ n ih => rw [qcPow, mul, ih, pow_succ]

lemma sqC (z : QComplex) : (qcNormSq z : ℝ) = ‖C z‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, C, qcNormSq]

lemma disk {z : QComplex} {r : ℚ} (hr : 0 ≤ r) (h : qcNormSq z ≤ r * r) :
    ‖C z‖ ≤ (r : ℝ) := by
  have t : (qcNormSq z : ℝ) ≤ (r : ℝ) * r := by exact_mod_cast h
  rw [sqC, ← sq] at t
  exact le_of_sq_le_sq t (by positivity)

lemma scaled (z w : QComplex) (m : ℕ) :
    qcNormSq (qcSub z w) * ((m : ℚ) * m) ≤ 1 ↔
    ‖C z - C w‖ * (m : ℝ) ≤ 1 := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [sqC, sub, ← sq, ← mul_pow]
  constructor
  · intro h
    exact le_of_sq_le_sq (by simpa using h) (by norm_num)
  · intro h
    simpa using pow_le_pow_left₀ (by positivity) h 2

variable {D : QComplex → Prop} {f g : QComplex → QComplex} {L K : ℚ}

lemma lip (hl : 0 ≤ L) :
    IsLipschitzOn D f L ↔ ∀ z w, D z → D w →
      ‖C (f z) - C (f w)‖ ≤ (L : ℝ) * ‖C z - C w‖ := by
  unfold IsLipschitzOn
  rw [and_iff_right hl]
  refine forall_congr' fun z => forall_congr' fun w =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [sqC, sqC, sub, sub, ← sq, ← mul_pow]
  exact ⟨fun h => le_of_sq_le_sq h (by positivity),
    fun h => pow_le_pow_left₀ (by positivity) h 2⟩

lemma mono (h : IsLipschitzOn D f L) (hl : L ≤ K) : IsLipschitzOn D f K := by
  apply (lip (h.1.trans hl)).mpr
  intro z w hz hw
  exact ((lip h.1).mp h z w hz hw).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (norm_nonneg _))

lemma modulus {l : ℕ} (h : IsLipschitzOn D f l) :
    HasUniformModulus D f (lipModulus l) := by
  intro k z w hz hw t
  apply (scaled _ _ _).mpr
  have a := (scaled _ _ _).mp t
  have b := (lip h.1).mp h z w hz hw
  unfold lipModulus at a
  push_cast at *
  calc
    _ ≤ (l * ‖C z - C w‖) * (k + 1 : ℝ) := by gcongr
    _ = ‖C z - C w‖ * (l * (k + 1 : ℝ)) := by ring
    _ ≤ _ := le_trans (by gcongr; linarith) a

lemma useMod {h : ℕ → ℕ} (hf : HasUniformModulus D f h) {z w : QComplex}
    (hz : D z) (hw : D w) (j : ℕ) {m : ℕ} (hm : h j ≤ m)
    (t : qcNormSq (qcSub z w) * (((m+1 : ℕ) : ℚ) * ↑(m+1 : ℕ)) ≤ 1) :
    ‖C (f z) - C (f w)‖ * (j + 1 : ℝ) ≤ 1 := by
  have u := (scaled _ _ _).mp t
  have v := hf j z w hz hw ((scaled _ _ _).mpr (le_trans (by gcongr) u))
  simpa using (scaled _ _ _).mp v

lemma plus (hf : IsLipschitzOn D f L) (hg : IsLipschitzOn D g K) :
    IsLipschitzOn D (fun z => qcAdd (f z) (g z)) (L + K) := by
  apply (lip (add_nonneg hf.1 hg.1)).mpr
  intro z w hz hw
  rw [add, add, add_sub_add_comm, Rat.cast_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((lip hf.1).mp hf z w hz hw)
    ((lip hg.1).mp hg z w hz hw))

lemma times {a : QComplex} (ha : qcNormSq a ≤ K * K) (hk : 0 ≤ K)
    (hf : IsLipschitzOn D f L) :
    IsLipschitzOn D (fun z => qcMul a (f z)) (K * L) := by
  apply (lip (mul_nonneg hk hf.1)).mpr
  intro z w hz hw
  rw [mul, mul, ← mul_sub, norm_mul, Rat.cast_mul, mul_assoc]
  exact mul_le_mul (disk hk ha) ((lip hf.1).mp hf z w hz hw)
    (norm_nonneg _) (by positivity)

lemma constLip (a : QComplex) : IsLipschitzOn D (fun _ => a) 0 := by
  apply (lip le_rfl).mpr
  intros
  simp

lemma powLip {R : ℚ} (hr : 0 ≤ R) (n : ℕ) :
    IsLipschitzOn (closedDisk R) (fun z => qcPow z n) (n * R ^ (n-1)) := by
  induction n with
  | zero => simpa [qcPow] using (constLip (D := closedDisk R) qcOne)
  | succ n ih =>
    apply (lip (by positivity)).mpr
    intro z w hz hw
    have a := (lip ih.1).mp ih z w hz hw
    rw [power, power] at a
    rw [power, power, pow_succ, pow_succ, Nat.add_sub_cancel]
    push_cast at *
    calc
      _ = ‖(C z ^ n - C w ^ n) * C z + C w ^ n * (C z - C w)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ ((n : ℝ) * (R : ℝ) ^ (n-1) * ‖C z - C w‖) * R +
          (R : ℝ) ^ n * ‖C z - C w‖ := by
        rw [norm_mul, norm_mul, norm_pow]
        have bz := disk hr hz
        have bw := disk hr hw
        gcongr
      _ = _ := by
        cases n with
        | zero => simp
        | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring

lemma poly (a : ℕ → QComplex) (B : ℕ → ℚ) (R : ℚ) (N : ℕ)
    (hr : 0 ≤ R) (h : ∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) :
    IsLipschitzOn (closedDisk R) (evalPoly a N) (polyLipBound B R N) := by
  induction N with
  | zero => simpa [evalPoly, polyLipBound] using (constLip (D := closedDisk R) qcZero)
  | succ n ih =>
    obtain ⟨hb, ha⟩ := h n (by omega)
    have t := plus (ih fun i hi => h i (by omega)) (times ha hb (powLip hr n))
    rw [← mul_assoc, mul_comm (B n)] at t
    exact t

def E (n : ℕ) : ℚ := 1 / (natFact n : ℚ)

lemma factPos (n : ℕ) : 0 < (natFact n : ℚ) := by
  induction n <;> rw [natFact] <;> push_cast <;> positivity

lemma epos (n : ℕ) : 0 ≤ E n := by
  unfold E
  have := factPos n
  positivity

lemma estep (n : ℕ) : polyLipBound E 1 (n+1) + 2 * E n ≤ 3 := by
  induction n with
  | zero => norm_num [polyLipBound, E, natFact]
  | succ n ih =>
    have eq : ((n+1 : ℕ) : ℚ) * E (n+1) = E n := by
      unfold E
      rw [natFact]
      push_cast
      field_simp
    rw [polyLipBound, eq, one_pow, mul_one]
    cases n with
    | zero => norm_num [polyLipBound, E, natFact]
    | succ n =>
      push_cast at eq
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (epos (n+1+1))]

lemma exponential (n : ℕ) : IsLipschitzOn (closedDisk 1) (expPartial n) 3 := by
  apply mono (poly (fun i => qcOfRat (E i)) E 1 n (by norm_num) (by
    intro i _
    exact ⟨epos i, by simp [qcNormSq, qcOfRat]⟩))
  cases n with
  | zero => norm_num [polyLipBound]
  | succ n => linarith [estep n, epos n]

lemma dir (a : ℕ → QComplex) (p : ℕ → QComplex → QComplex) (B N : ℕ)
    (ha : ∀ i, 1 ≤ i → i ≤ N → qcNormSq (a i) ≤ (B : ℚ) * B)
    (hp : ∀ i, 1 ≤ i → i ≤ N → IsLipschitzOn D (p i) (1 / ((i : ℚ) * i))) :
    IsLipschitzOn D (dirichletPartial a p N) (↑(2 * B : ℕ)) := by
  have aux (n : ℕ) (hn : n+1 ≤ N) :
      IsLipschitzOn D (dirichletPartial a p (n+1))
        (B * (2 - 1 / ((n : ℚ) + 1))) := by
    induction n with
    | zero =>
      have t := plus (constLip (D := D) qcZero)
        (times (ha 1 le_rfl hn) (by positivity) (hp 1 le_rfl hn))
      norm_num at t ⊢
      exact t
    | succ n ih =>
      apply mono (plus (ih (by omega)) (times (ha _ (by omega) hn)
        (by positivity) (hp _ (by omega) hn)))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      field_simp
      nlinarith
  cases N with
  | zero =>
    exact mono (constLip qcZero) (by positivity)
  | succ n =>
    apply mono (aux n le_rfl)
    push_cast
    rw [mul_comm (2 : ℚ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

lemma attain (f : ℚ → ℚ) (m j : ℕ) (hj : j ≤ m) :
    ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ f x = gridMax f m j := by
  induction j with
  | zero => exact ⟨0, le_rfl, zero_le_one, rfl⟩
  | succ j ih =>
    rw [gridMax]
    rcases le_total (gridMax f m j) (f (↑(j+1 : ℕ) / (m : ℚ))) with h | h
    · rw [max_eq_right h]
      have hm : 0 < m := by omega
      exact ⟨_, by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj), rfl⟩
    · rw [max_eq_left h]
      exact ih (by omega)

lemma grid (f : ℚ → ℚ) (m i j : ℕ) (hi : i ≤ j) :
    f ((i : ℚ) / m) ≤ gridMax f m j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hi, gridMax]
  | succ j ih =>
    rw [gridMax]
    by_cases h : i = j+1
    · subst i
      exact le_max_right _ _
    · exact le_max_of_le_left (ih (by omega))

lemma approx (f : ℚ → ℚ) (h : ℕ → ℕ) (hf : HasRealUniformModulus f h)
    (k : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    f x ≤ approxSup f h k + 1 / (↑(k+1 : ℕ) : ℚ) := by
  let m := h k + 1
  have hm : 0 < (m : ℚ) := by unfold m; positivity
  let i := ⌊x * m⌋₊
  let y := (i : ℚ) / m
  have hi : (i : ℚ) ≤ x * m := Nat.floor_le (by positivity)
  have hy : y ≤ x := (div_le_iff₀ hm).mpr hi
  have hi' : i ≤ m := by
    exact_mod_cast hi.trans (mul_le_of_le_one_left hm.le hx')
  have e : (x-y) * m ≤ 1 := by
    unfold y
    rw [sub_mul, div_mul_cancel₀ _ hm.ne']
    linarith [show x * m < (i : ℚ) + 1 from Nat.lt_floor_add_one _]
  have t := hf k x y hx hx' (by unfold y; positivity) (hy.trans hx') (by
    change (x-y)*(x-y)*((m : ℚ)*m) ≤ 1
    rw [mul_mul_mul_comm]
    exact mul_le_one₀ e (mul_nonneg (sub_nonneg.mpr hy) hm.le) e)
  rw [mul_mul_mul_comm, ← sq] at t
  have u : (f x - f y) * (↑(k+1 : ℕ) : ℚ) ≤ 1 :=
    le_of_sq_le_sq (by simpa using t) (by norm_num)
  have v := (le_div_iff₀ (by positivity)).mpr u
  have w : f y ≤ approxSup f h k := grid f m i m hi'
  linarith

lemma halfProd {a b : ℂ} {m k : ℕ} (ha : ‖a‖ ≤ (m : ℝ))
    (hb : ‖b‖ * (↑(2*m*(k+1) : ℕ) + 1 : ℝ) ≤ 1) :
    2 * (‖a * b‖ * (k + 1 : ℝ)) ≤ 1 := by
  push_cast at hb
  rw [norm_mul]
  calc
    _ ≤ 2 * ((m * ‖b‖) * (k + 1 : ℝ)) := by gcongr
    _ = ‖b‖ * (2 * m * (k + 1 : ℝ)) := by ring
    _ ≤ _ := le_trans (by gcongr; linarith) hb

end ModProof

open ModProof

theorem OMA.solution : type_of% @OMA.S_mo_224521.main := by
  refine ⟨⟨fun _ _ _ h => modulus h, ?_, ?_, ?_⟩, poly, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro D f g hf hg F G k z w hz hw t
    unfold sumModulus at t
    have a := useMod F hz hw (2*k+1) (le_max_left _ _) t
    have b := useMod G hz hw (2*k+1) (le_max_right _ _) t
    apply (scaled _ _ _).mpr
    rw [ModProof.add, ModProof.add, add_sub_add_comm]
    push_cast at *
    refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) ?_
    linarith
  · intro D E f g hf hg H F G k z w hz hw t
    exact G k _ _ (H z hz) (H w hw) (F (hg k) z w hz hw t)
  · intro D f g m hf hg A B F G k z w hz hw t
    unfold mulModulus at t
    have a := useMod F hz hw (2*m*(k+1)) (le_max_left _ _) t
    have b := useMod G hz hw (2*m*(k+1)) (le_max_right _ _) t
    have u : ‖C (f z)‖ ≤ (m : ℝ) := by
      simpa using disk (by positivity) (A z hz)
    have v : ‖C (g w)‖ ≤ (m : ℝ) := by
      simpa using disk (by positivity) (B w hw)
    apply (scaled _ _ _).mpr
    rw [ModProof.mul, ModProof.mul, show C (f z) * C (g z) - C (f w) * C (g w) =
      C (f z) * (C (g z) - C (g w)) + C (g w) * (C (f z) - C (f w)) by ring]
    rw [Nat.cast_add, Nat.cast_one]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) ?_
    linarith [halfProd u b, halfProd v a]
  · intro D f s r h H S k z w hz hw t
    have a := (scaled _ _ _).mp (H k z hz)
    have b := (scaled _ _ _).mp (S (r k) (3*k+2) z w hz hw t)
    have c := (scaled _ _ _).mp (H k w hw)
    apply (scaled _ _ _).mpr
    have u := dist_triangle (C (f z)) (C (s (r k) z)) (C (f w))
    have v := dist_triangle (C (s (r k) z)) (C (s (r k) w)) (C (f w))
    simp only [dist_eq_norm] at u v
    rw [norm_sub_rev (C (s (r k) w))] at v
    push_cast at *
    refine le_trans (mul_le_mul_of_nonneg_right (u.trans (add_le_add_right v _))
      (by positivity)) ?_
    linarith
  · intro n
    exact ⟨exponential n, modulus (by norm_num; exact exponential n)⟩
  · intro D a p B N ha hp
    have t := dir a p B N ha hp
    exact ⟨t, modulus t⟩
  · intro f h hf
    exact ⟨fun k => attain f (h k + 1) _ le_rfl, ModProof.approx f h hf⟩
