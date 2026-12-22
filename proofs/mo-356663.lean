import OMAStatements.S_mo_356663

-- Problem: A quantitative characterization of bounded approximation property
-- Upstream: formal-conjectures statements/mo-356663.lean:0 (declaration OMA.S_mo_356663.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
--
-- The statement is false. If a Banach space has the approximation property and all its weakly
-- compact sets are norm compact, then the hypothesis of `main` holds with `M = 1`. We build such a
-- space without the bounded approximation property: an `ℓ¹`-sum of renormings of an `ℓ¹`-sum of
-- finite-dimensional subspaces of a quotient of `c₀` without the approximation property.
--
-- The namespace `MO212566` below (the quotient of `c₀` and its trace functionals) is copied from
-- the accepted proof of mo-212566, with its last two theorems left out.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/proofs/mo-212566.lean (via LTS Wiki)

/-!
# A quotient of `c₀` without the approximation property

We prove `OMA.S_mo_212566.main`. Index by finite binary words and split them into finite blocks: each
word of length less than two forms its own block; for longer words, the key records the length, the last
two bits, and the bits before those last two at the positions congruent to `r(w)` modulo 8. For each
block `B` and each sign pattern `ε : B → {±1}` reserve one coordinate of `c₀`; this gives vectors `e_w`
and functionals `f_w` with `f_w (e_v) = [w = v]`. Put `z_u = f_{u0} - f_{u1} + Σ_{a,b} f_{uab}`,
`M = ⋂ ker z_u` and `X = c₀ ⧸ M`. In `X`, `x_u = (e_{u0} - e_{u1}) / 2 = (Σ_{a,b} e_{uab}) / 4`.

The trace `β_n(T) = 2^{-n} Σ_{|u| = n} z_u (T x_u)` equals `1` for the identity and tends to `0` for
every finite-rank `T`. Let `K` be the union of `{0, x_[]}` and the scaled finite sets `s_n F_n`, which
tend uniformly to zero; `K` is compact. Random-sign averaging over groups of words in distinct blocks
bounds `|β_n(S) - β_{n+1}(S)|` by `10√2 · s_n · sup_{y ∈ K} ‖S y‖`. Bounding `β_0` and summing the
differences gives `|β_N(S)| ≤ CConst · sup_{y ∈ K} ‖S y‖`. Applied to `S = I - T`, this rules out a
uniform error below `1 / (2 · CConst)` on `K` for every finite-rank `T`.
The construction is inspired by Enflo's trace method and by Szankowski's construction of subspaces
without the approximation property.
-/

namespace MO212566

open scoped ZeroAtInfty

/-! ### 0. Finite sign-average and block Cauchy–Schwarz -/

/-- Sign function `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Bit sign `(-1)^b`: `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

lemma sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

lemma abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

lemma sum_sign_mul_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ η : ι → Bool, sign (η i) * sign (η j)) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    simp [sign_mul_self]
  · rw [if_neg h]
    let flip : (ι → Bool) → (ι → Bool) := fun η => Function.update η i (!η i)
    have hinv : Function.Involutive flip := fun η => by
      ext k
      by_cases hk : k = i
      · subst hk; simp [flip]
      · simp [flip, hk]
    let p : Equiv.Perm (ι → Bool) := hinv.toPerm flip
    have hsum :
        (∑ η : ι → Bool, sign (η i) * sign (η j)) =
          ∑ η : ι → Bool, sign (p η i) * sign (p η j) :=
      (Equiv.sum_comp p (fun η : ι → Bool => sign (η i) * sign (η j))).symm
    have hneg :
        (∑ η : ι → Bool, sign (p η i) * sign (p η j)) =
          -(∑ η : ι → Bool, sign (η i) * sign (η j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hi : p η i = !η i := by simp [p, Function.Involutive.toPerm, flip]
      have hj : p η j = η j := by
        simp [p, Function.Involutive.toPerm, flip, Ne.symm h]
      rw [hi, hj, sign_not, neg_mul]
    linarith

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ i : ι, ∑ j : ι, (a i - a j) ^ 2) =
        2 * ((Fintype.card ι : ℝ) * (∑ i : ι, (a i) ^ 2) - (∑ i : ι, a i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j : ι, (a i - a j) ^ 2) =
        (Fintype.card ι : ℝ) * (a i) ^ 2 - (2 * ∑ j : ι, a j) * a i + ∑ j : ι, (a j) ^ 2 := by
      intro i
      have hterm : ∀ j : ι, (a i - a j) ^ 2 = (a i) ^ 2 - (2 * a i) * a j + (a j) ^ 2 := by
        intro j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

theorem sign_average_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ι → V) (φ : ι → (V →L[ℝ] ℝ)) (T : V →L[ℝ] V) :
    ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
      (∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))) =
      ∑ i : ι, φ i (T (v i)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∀ η : ι → Bool,
      (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j)) =
        ∑ i : ι, ∑ j : ι, (sign (η i) * sign (η j)) * φ i (T (v j)) := by
    intro η
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : ι,
      (∑ η : ι → Bool, ∑ j : ι, (sign (η i) * sign (η j)) * φ i (T (v j))) =
        (Fintype.card (ι → Bool) : ℝ) * φ i (T (v i)) := by
    intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_sign_mul_sign]
    simp
  simp_rw [hinner, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ (ne_of_gt hcard_pos)]

theorem abs_sum_le_of_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ι → V) (φ : ι → (V →L[ℝ] ℝ)) (T : V →L[ℝ] V)
    {A B : ℝ} (hA : 0 ≤ A)
    (hφ : ∀ η : ι → Bool, ‖∑ i : ι, sign (η i) • φ i‖ ≤ A)
    (hTv : ∀ η : ι → Bool, ‖T (∑ j : ι, sign (η j) • v j)‖ ≤ B) :
    |∑ i : ι, φ i (T (v i))| ≤ A * B := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [← sign_average_eq v φ T, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  have hsum_le :
      |∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))| ≤
        (Fintype.card (ι → Bool) : ℝ) * (A * B) := by
    calc
      |∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))|
          ≤ ∑ η : ι → Bool, |(∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η : ι → Bool, (A * B) := by
        refine Finset.sum_le_sum fun η _ => ?_
        have h1 : |(∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))| ≤
            ‖∑ i : ι, sign (η i) • φ i‖ * ‖T (∑ j : ι, sign (η j) • v j)‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (∑ i : ι, sign (η i) • φ i)
              (T (∑ j : ι, sign (η j) • v j))
        exact h1.trans (mul_le_mul (hφ η) (hTv η) (norm_nonneg _) hA)
      _ = (Fintype.card (ι → Bool) : ℝ) * (A * B) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        |∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))|
        ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * ((Fintype.card (ι → Bool) : ℝ) * (A * B)) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = A * B := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) _

noncomputable def blockF {B : Type*} [Fintype B] [DecidableEq B] (w : B) :
    ((B → Bool) → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ((Fintype.card (B → Bool) : ℝ)⁻¹) * ∑ ε : B → Bool, sign (ε w) * x ε
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∀ ε : B → Bool, sign (ε w) * (c * x ε) = c * (sign (ε w) * x ε) := by
          intro ε; ring
        simp_rw [h, ← Finset.mul_sum]
        ring }
    1
    (fun x => by
      have hcard_pos : (0 : ℝ) < (Fintype.card (B → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hcard_pos)]
      have hsum : |∑ ε : B → Bool, sign (ε w) * x ε| ≤ (Fintype.card (B → Bool) : ℝ) * ‖x‖ := by
        calc
          |∑ ε : B → Bool, sign (ε w) * x ε|
              ≤ ∑ ε : B → Bool, |sign (ε w) * x ε| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ε : B → Bool, ‖x‖ := by
            refine Finset.sum_le_sum fun ε _ => ?_
            rw [abs_mul, abs_sign, one_mul]
            exact norm_le_pi_norm x ε
          _ = (Fintype.card (B → Bool) : ℝ) * ‖x‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      calc
        (Fintype.card (B → Bool) : ℝ)⁻¹ * |∑ ε : B → Bool, sign (ε w) * x ε|
            ≤ (Fintype.card (B → Bool) : ℝ)⁻¹ * ((Fintype.card (B → Bool) : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
        _ = ‖x‖ := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) _)

theorem norm_signed_sum_blockF_le_sqrt
    {B : Type*} [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → B) (hw : Function.Injective w) (η : ι → Bool) :
    ‖∑ k : ι, sign (η k) • blockF (w k)‖ ≤ Real.sqrt (Fintype.card ι) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (B → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set g : (B → Bool) → ℝ := fun ε => ∑ k : ι, sign (η k) * sign (ε (w k))
  have heval : (∑ k : ι, sign (η k) • blockF (w k)) x =
      (Fintype.card (B → Bool) : ℝ)⁻¹ * ∑ ε : B → Bool, g ε * x ε := by
    rw [sum_apply]
    simp_rw [smul_apply, smul_eq_mul, blockF, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∀ k : ι,
        sign (η k) * ((Fintype.card (B → Bool) : ℝ)⁻¹ * ∑ ε : B → Bool, sign (ε (w k)) * x ε) =
          (Fintype.card (B → Bool) : ℝ)⁻¹ *
            ∑ ε : B → Bool, (sign (η k) * sign (ε (w k))) * x ε := by
      intro k
      rw [← mul_assoc, mul_comm (sign (η k)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ε _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ => by
      simp [g, Finset.sum_mul]
  rw [Real.norm_eq_abs, heval, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  have hsum_abs : |∑ ε : B → Bool, g ε * x ε| ≤ (∑ ε : B → Bool, |g ε|) * ‖x‖ := by
    calc
      |∑ ε : B → Bool, g ε * x ε|
          ≤ ∑ ε : B → Bool, |g ε * x ε| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ε : B → Bool, |g ε| * ‖x‖ := by
        refine Finset.sum_le_sum fun ε _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x ε) (abs_nonneg _)
      _ = (∑ ε : B → Bool, |g ε|) * ‖x‖ := by rw [← Finset.sum_mul]
  have hsq : (∑ ε : B → Bool, (g ε) ^ 2) = (Fintype.card ι : ℝ) * (Fintype.card (B → Bool) : ℝ) := by
    have hterm : ∀ ε : B → Bool,
        (g ε) ^ 2 = ∑ k : ι, ∑ l : ι,
          (sign (η k) * sign (η l)) * (sign (ε (w k)) * sign (ε (w l))) := by
      intro ε
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ k : ι,
        (∑ ε : B → Bool, ∑ l : ι,
          (sign (η k) * sign (η l)) * (sign (ε (w k)) * sign (ε (w l)))) =
          (Fintype.card (B → Bool) : ℝ) := by
      intro k
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_sign_mul_sign]
      have hsimp : ∀ l : ι,
          (sign (η k) * sign (η l)) *
            (if w k = w l then (Fintype.card (B → Bool) : ℝ) else 0) =
            if l = k then (Fintype.card (B → Bool) : ℝ) else 0 := by
        intro l
        by_cases hlk : l = k
        · subst hlk
          simp [sign_mul_self]
        · have hne : w k ≠ w l := fun heq => hlk (hw heq).symm
          simp [hlk, hne]
      simp_rw [hsimp]
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have havg_le : (Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|) ≤
      Real.sqrt (Fintype.card ι) := by
    have hcs := sq_sum_le_card_mul_sum_sq (fun ε : B → Bool => |g ε|)
    simp_rw [sq_abs] at hcs
    rw [hsq] at hcs
    have hnonneg : 0 ≤ (Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|) :=
      mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hsq_le : ((Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)) ^ 2 ≤
        (Fintype.card ι : ℝ) := by
      rw [mul_pow, inv_pow]
      have hcard_sq_pos : (0 : ℝ) < (Fintype.card (B → Bool) : ℝ) ^ 2 := sq_pos_of_pos hcard_pos
      calc
        ((Fintype.card (B → Bool) : ℝ) ^ 2)⁻¹ * (∑ ε : B → Bool, |g ε|) ^ 2
            ≤ ((Fintype.card (B → Bool) : ℝ) ^ 2)⁻¹ *
              ((Fintype.card (B → Bool) : ℝ) *
                ((Fintype.card ι : ℝ) * (Fintype.card (B → Bool) : ℝ))) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hcard_sq_pos.le)
        _ = (Fintype.card ι : ℝ) := by
          field_simp [ne_of_gt hcard_pos]
    calc
      (Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)
          = Real.sqrt (((Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)) ^ 2) :=
        (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (Fintype.card ι) := Real.sqrt_le_sqrt hsq_le
  calc
    (Fintype.card (B → Bool) : ℝ)⁻¹ * |∑ ε : B → Bool, g ε * x ε|
        ≤ (Fintype.card (B → Bool) : ℝ)⁻¹ * ((∑ ε : B → Bool, |g ε|) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hcard_pos.le)
    _ = ((Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)) * ‖x‖ := by ring
    _ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := mul_le_mul_of_nonneg_right havg_le (norm_nonneg _)

/-! ### 1. Binary words, block keys, and coordinate embedding into `ℕ` -/

abbrev Word := List Bool

def wordsOfLen : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (wordsOfLen n).image (fun u => u ++ [false]) ∪
      (wordsOfLen n).image (fun u => u ++ [true])

lemma mem_wordsOfLen (w : Word) (n : ℕ) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [hu]
    · intro hlen
      have hne : w ≠ [] := by intro h; simp [h] at hlen
      have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      have hdl : w.dropLast.length = n := by simp [hlen]
      cases hb : w.getLast hne
      · left; exact ⟨w.dropLast, hdl, by simpa [hb] using hsplit⟩
      · right; exact ⟨w.dropLast, hdl, by simpa [hb] using hsplit⟩

lemma card_wordsOfLen (n : ℕ) : (wordsOfLen n).card = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    have hdisj : Disjoint ((wordsOfLen n).image (fun u => u ++ [false]))
        ((wordsOfLen n).image (fun u => u ++ [true])) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
      have := congrArg List.reverse heq
      simp at this
    have hinj_f : Function.Injective (fun u : Word => u ++ [false]) := fun _ _ h =>
      (List.append_left_inj [false]).mp h
    have hinj_t : Function.Injective (fun u : Word => u ++ [true]) := fun _ _ h =>
      (List.append_left_inj [true]).mp h
    simp only [wordsOfLen]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_f,
      Finset.card_image_of_injective _ hinj_t, ih, pow_succ]
    ring

def residue (l : ℕ) (a b : Bool) : ℕ :=
  4 * (l % 2) + 2 * a.toNat + b.toNat

def sampleBits (w : Word) (r : ℕ) : List Bool :=
  ((List.range (w.length - 2)).filter (fun i => i % 8 = r)).map (fun i => w.getD i false)

inductive BlockKey : Type
  | singleton (w : Word) : BlockKey
  | normal (l : ℕ) (a b : Bool) (sampled : List Bool) : BlockKey
  deriving DecidableEq

def blockKey (w : Word) : BlockKey :=
  if w.length < 2 then
    BlockKey.singleton w
  else
    let l := w.length
    let a := w.getD (l - 2) false
    let b := w.getD (l - 1) false
    BlockKey.normal l a b (sampleBits w (residue l a b))

def blockKeyLen : BlockKey → ℕ
  | BlockKey.singleton w => w.length
  | BlockKey.normal l _ _ _ => l

lemma blockKeyLen_blockKey (w : Word) : blockKeyLen (blockKey w) = w.length := by
  unfold blockKey
  split_ifs <;> rfl

def blockFinset (k : BlockKey) : Finset Word :=
  (wordsOfLen (blockKeyLen k)).filter (fun w => blockKey w = k)

abbrev BlockWords (k : BlockKey) : Type := { w : Word // w ∈ blockFinset k }

lemma mem_blockFinset (w : Word) (k : BlockKey) : w ∈ blockFinset k ↔ blockKey w = k := by
  simp only [blockFinset, Finset.mem_filter, mem_wordsOfLen]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← h, blockKeyLen_blockKey]

lemma mem_blockFinset_self (w : Word) : w ∈ blockFinset (blockKey w) :=
  (mem_blockFinset w (blockKey w)).mpr rfl

instance instCountableBlockKey : Countable BlockKey := by
  have hinj : Function.Injective (fun k : BlockKey =>
      match k with
      | BlockKey.singleton w => Sum.inl w
      | BlockKey.normal l a b s => Sum.inr (l, a, b, s)) := by
    rintro (w₁ | ⟨l₁, a₁, b₁, s₁⟩) (w₂ | ⟨l₂, a₂, b₂, s₂⟩) h <;> simp_all
  exact hinj.countable

abbrev Coord : Type := Σ k : BlockKey, (BlockWords k → Bool)

noncomputable def enc : Coord → ℕ :=
  Classical.choose (Countable.exists_injective_nat Coord)

lemma enc_injective : Function.Injective enc :=
  Classical.choose_spec (Countable.exists_injective_nat Coord)

/-! ### 2. Coordinate vectors `e_w` and functionals `f_w` on `C₀(ℕ, ℝ)` -/

/-- Wrapper around `C₀(ℕ, ℝ)` with a single canonical `NormedAddCommGroup` / `NormedSpace ℝ`
instance, avoiding the `instMetricSpace` vs `instNormedAddCommGroup` topology diamond on
`C₀(ℕ, ℝ) →L[ℝ] _`. Definitionally equal to `C₀(ℕ, ℝ)`. -/
def C0Space : Type := C₀(ℕ, ℝ)

noncomputable instance : NormedAddCommGroup C0Space :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup

noncomputable instance : NormedSpace ℝ C0Space :=
  inferInstanceAs (NormedSpace ℝ C₀(ℕ, ℝ))

def toC0 (x : C0Space) : C₀(ℕ, ℝ) := x

def c0Eval (x : C0Space) (n : ℕ) : ℝ := (toC0 x) n

lemma c0Eval_add (x y : C0Space) (n : ℕ) : c0Eval (x + y) n = c0Eval x n + c0Eval y n := rfl

lemma c0Eval_smul (r : ℝ) (x : C0Space) (n : ℕ) : c0Eval (r • x) n = r * c0Eval x n := rfl

lemma c0Eval_zero (n : ℕ) : c0Eval 0 n = 0 := rfl

lemma abs_c0Eval_le_norm (x : C0Space) (n : ℕ) : |c0Eval x n| ≤ ‖x‖ := by
  change |c0Eval x n| ≤ ‖toC0 x‖
  simpa [c0Eval, Real.norm_eq_abs] using
    BoundedContinuousFunction.norm_coe_le_norm (toC0 x).toBCF n

lemma norm_c0_le (x : C0Space) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n : ℕ, |c0Eval x n| ≤ C) :
    ‖x‖ ≤ C := by
  change ‖toC0 x‖ ≤ C
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  intro n
  simpa [c0Eval, Real.norm_eq_abs] using h n

noncomputable def ofFinsetSupport (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ n, n ∉ S → g n = 0) :
    C0Space :=
  ({ toFun := g
     continuous_toFun := continuous_of_discreteTopology
     zero_at_infty' := by
       rw [Filter.cocompact_eq_cofinite]
       refine tendsto_nhds_of_eventually_eq ?_
       rw [Filter.eventually_cofinite]
       refine S.finite_toSet.subset ?_
       intro n hn
       by_contra hnot
       exact hn (hg n hnot) } : C₀(ℕ, ℝ))

@[simp]
lemma c0Eval_ofFinsetSupport (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ n, n ∉ S → g n = 0) (n : ℕ) :
    c0Eval (ofFinsetSupport S g hg) n = g n := rfl

noncomputable def restrictBlock (k : BlockKey) : C0Space →L[ℝ] ((BlockWords k → Bool) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ε => c0Eval x (enc ⟨k, ε⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      simp only [one_mul]
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro ε
      change |c0Eval x (enc ⟨k, ε⟩)| ≤ ‖x‖
      exact abs_c0Eval_le_norm x (enc ⟨k, ε⟩))

lemma norm_restrictBlock_le_one (k : BlockKey) : ‖restrictBlock k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def eVec (w : Word) : C0Space :=
  ofFinsetSupport
    (Finset.univ.image (fun ε : BlockWords (blockKey w) → Bool => enc ⟨blockKey w, ε⟩))
    (fun n =>
      if h : ∃ ε : BlockWords (blockKey w) → Bool, enc ⟨blockKey w, ε⟩ = n then
        sign (Classical.choose h ⟨w, mem_blockFinset_self w⟩)
      else 0)
    (fun n hn => by
      rw [dif_neg]
      rintro ⟨ε, rfl⟩
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ ε)))

lemma eVec_apply_enc (w : Word) (k : BlockKey) (ε : BlockWords k → Bool) :
    c0Eval (eVec w) (enc ⟨k, ε⟩) =
      if hk : blockKey w = k then sign (ε ⟨w, (mem_blockFinset w k).mpr hk⟩) else 0 := by
  rw [eVec, c0Eval_ofFinsetSupport]
  by_cases hk : blockKey w = k
  · subst hk
    have hex : ∃ ε' : BlockWords (blockKey w) → Bool,
        enc ⟨blockKey w, ε'⟩ = enc ⟨blockKey w, ε⟩ := ⟨ε, rfl⟩
    rw [dif_pos hex, dif_pos rfl]
    have hch : Classical.choose hex = ε := by
      have hspec := enc_injective (Classical.choose_spec hex)
      exact eq_of_heq (Sigma.mk.inj hspec).2
    rw [hch]
  · rw [dif_neg, dif_neg hk]
    rintro ⟨ε', hε'⟩
    exact hk (Sigma.mk.inj (enc_injective hε')).1

lemma eVec_apply_eq_zero_of_not_mem (w : Word) (n : ℕ)
    (hn : ∀ ε : BlockWords (blockKey w) → Bool, enc ⟨blockKey w, ε⟩ ≠ n) :
    c0Eval (eVec w) n = 0 := by
  rw [eVec, c0Eval_ofFinsetSupport, dif_neg]
  rintro ⟨ε, hε⟩
  exact hn ε hε

noncomputable def fFunc (w : Word) : C0Space →L[ℝ] ℝ :=
  (blockF ⟨w, mem_blockFinset_self w⟩).comp (restrictBlock (blockKey w))

/-! ### 3. Biorthogonality, (E1), and (E2) -/

lemma fFunc_eVec (w v : Word) : fFunc w (eVec v) = if w = v then 1 else 0 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  change (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
      ∑ ε : BlockWords (blockKey w) → Bool,
        sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval (eVec v) (enc ⟨blockKey w, ε⟩) = _
  simp_rw [eVec_apply_enc]
  by_cases hk : blockKey v = blockKey w
  · simp_rw [dif_pos hk]
    rw [sum_sign_mul_sign]
    by_cases hwv : w = v
    · subst hwv
      rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
    · have hne : (⟨w, mem_blockFinset_self w⟩ : BlockWords (blockKey w)) ≠
          ⟨v, (mem_blockFinset v (blockKey w)).mpr hk⟩ := by
        intro h
        exact hwv (congrArg Subtype.val h)
      rw [if_neg hne, if_neg hwv, mul_zero]
  · simp_rw [dif_neg hk, mul_zero, Finset.sum_const_zero, mul_zero]
    have hwv : w ≠ v := fun h => hk (by rw [h])
    rw [if_neg hwv]

lemma norm_eVec_le_one (w : Word) : ‖eVec w‖ ≤ 1 := by
  refine norm_c0_le (eVec w) zero_le_one fun n => ?_
  rw [eVec, c0Eval_ofFinsetSupport]
  split_ifs
  · rw [abs_sign]
  · norm_num

lemma norm_fFunc_le_one (w : Word) : ‖fFunc w‖ ≤ 1 := by
  unfold fFunc
  have h1 : ‖blockF (⟨w, mem_blockFinset_self w⟩ : BlockWords (blockKey w))‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖(blockF ⟨w, mem_blockFinset_self w⟩).comp (restrictBlock (blockKey w))‖
        ≤ ‖blockF (⟨w, mem_blockFinset_self w⟩ : BlockWords (blockKey w))‖ *
          ‖restrictBlock (blockKey w)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 (norm_restrictBlock_le_one _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Estimate (E1): a signed sum of `e_w` from distinct blocks has sup norm `≤ 1`. -/
lemma norm_signed_sum_eVec_le_one {ι : Type*} [Fintype ι]
    (w : ι → Word) (hw : Function.Injective (fun i => blockKey (w i))) (η : ι → Bool) :
    ‖∑ i : ι, sign (η i) • eVec (w i)‖ ≤ 1 := by
  classical
  refine norm_c0_le _ zero_le_one fun n => ?_
  have heval : c0Eval (∑ i : ι, sign (η i) • eVec (w i)) n =
      ∑ i : ι, sign (η i) * c0Eval (eVec (w i)) n := by
    have hcoe : ∀ (s : Finset ι) (f : ι → C0Space),
        c0Eval (∑ i ∈ s, f i) n = ∑ i ∈ s, c0Eval (f i) n := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [c0Eval_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, c0Eval_add, ih]
    rw [hcoe]
    rfl
  rw [heval]
  by_cases hex : ∃ i : ι, ∃ ε : BlockWords (blockKey (w i)) → Bool,
      enc ⟨blockKey (w i), ε⟩ = n
  · obtain ⟨i₀, ε₀, hε₀⟩ := hex
    have hother : ∀ i : ι, i ≠ i₀ → sign (η i) * c0Eval (eVec (w i)) n = 0 := by
      intro i hi
      have hzero : c0Eval (eVec (w i)) n = 0 := by
        apply eVec_apply_eq_zero_of_not_mem
        intro ε hε
        have hsig := enc_injective (hε.trans hε₀.symm)
        exact hi (hw (Sigma.mk.inj hsig).1)
      rw [hzero, mul_zero]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => hother i hi) (fun h => absurd (Finset.mem_univ i₀) h)]
    rw [abs_mul, abs_sign, one_mul]
    exact (abs_c0Eval_le_norm (eVec (w i₀)) n).trans (norm_eVec_le_one (w i₀))
  · push Not at hex
    have hall : ∀ i : ι, sign (η i) * c0Eval (eVec (w i)) n = 0 := by
      intro i
      rw [eVec_apply_eq_zero_of_not_mem (w i) n (fun ε => hex i ε), mul_zero]
    simp [hall]

/-- Estimate (E2): a signed sum of distinct `f_w` in one block has operator norm `≤ √|ι|`. -/
lemma norm_signed_sum_fFunc_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : BlockKey) (w : ι → Word) (hw_inj : Function.Injective w)
    (hw_blk : ∀ i, blockKey (w i) = k) (η : ι → Bool) :
    ‖∑ i : ι, sign (η i) • fFunc (w i)‖ ≤ Real.sqrt (Fintype.card ι) := by
  let w' : ι → BlockWords k := fun i => ⟨w i, (mem_blockFinset (w i) k).mpr (hw_blk i)⟩
  have hw'_inj : Function.Injective w' := fun i j h => hw_inj (congrArg Subtype.val h)
  have hcomp : (∑ i : ι, sign (η i) • fFunc (w i)) =
      (∑ i : ι, sign (η i) • blockF (w' i)).comp (restrictBlock k) := by
    ext x
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hbi : blockKey (w i) = k := hw_blk i
    cases hbi
    rfl
  rw [hcomp]
  calc
    ‖(∑ i : ι, sign (η i) • blockF (w' i)).comp (restrictBlock k)‖
        ≤ ‖∑ i : ι, sign (η i) • blockF (w' i)‖ * ‖restrictBlock k‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Real.sqrt (Fintype.card ι) * 1 :=
      mul_le_mul (norm_signed_sum_blockF_le_sqrt w' hw'_inj η)
        (norm_restrictBlock_le_one k) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card ι) := mul_one _

/-! ### 4. Functionals `z_u`, closed subspace `M`, quotient `X`, and `x_u` -/

noncomputable def zFunc (u : Word) : C0Space →L[ℝ] ℝ :=
  fFunc (u ++ [false]) - fFunc (u ++ [true]) +
    ∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b])

lemma norm_zFunc_le (u : Word) : ‖zFunc u‖ ≤ 6 := by
  unfold zFunc
  have h1 : ‖fFunc (u ++ [false]) - fFunc (u ++ [true])‖ ≤ 2 := by
    calc
      ‖fFunc (u ++ [false]) - fFunc (u ++ [true])‖
          ≤ ‖fFunc (u ++ [false])‖ + ‖fFunc (u ++ [true])‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_fFunc_le_one _) (norm_fFunc_le_one _)
      _ = 2 := by norm_num
  have h2 : ‖∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b])‖ ≤ 4 := by
    calc
      ‖∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b])‖
          ≤ ∑ a : Bool, ‖∑ b : Bool, fFunc (u ++ [a, b])‖ := norm_sum_le _ _
      _ ≤ ∑ a : Bool, ∑ b : Bool, ‖fFunc (u ++ [a, b])‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ _a : Bool, ∑ _b : Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => norm_fFunc_le_one _
      _ = 4 := by simp; norm_num
  linarith [norm_add_le (fFunc (u ++ [false]) - fFunc (u ++ [true]))
    (∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]))]

noncomputable def MSub : Submodule ℝ C0Space :=
  ⨅ u : Word, LinearMap.ker (zFunc u : C0Space →ₗ[ℝ] ℝ)

lemma isClosed_MSub : IsClosed (MSub : Set C0Space) := by
  have hset : (MSub : Set C0Space) = ⋂ u : Word, (zFunc u) ⁻¹' {0} := by
    ext x
    simp [MSub, LinearMap.mem_ker]
  rw [hset]
  exact isClosed_iInter fun u => isClosed_singleton.preimage (zFunc u).continuous

def XSpace : Type := C0Space ⧸ MSub

noncomputable instance : NormedAddCommGroup XSpace :=
  @Submodule.Quotient.normedAddCommGroup C0Space _ ℝ _ _ MSub isClosed_MSub

noncomputable instance : NormedSpace ℝ XSpace :=
  Submodule.Quotient.normedSpace MSub ℝ

noncomputable def qMk : C0Space →L[ℝ] XSpace :=
  LinearMap.mkContinuous (MSub.mkQ : C0Space →ₗ[ℝ] XSpace) 1
    (fun x => by
      change ‖(Submodule.Quotient.mk x : C0Space ⧸ MSub)‖ ≤ 1 * ‖x‖
      simpa using Submodule.Quotient.norm_mk_le MSub x)

lemma norm_qMk_le_one : ‖qMk‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def liftToX (L : C0Space →L[ℝ] ℝ)
    (hL : MSub ≤ LinearMap.ker (L : C0Space →ₗ[ℝ] ℝ)) : XSpace →L[ℝ] ℝ :=
  let f : XSpace →ₗ[ℝ] ℝ := MSub.liftQ (L : C0Space →ₗ[ℝ] ℝ) hL
  LinearMap.mkContinuous f ‖L‖ (by
    intro y
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hdenom : 0 < ‖L‖ + 1 := by linarith [norm_nonneg L]
    obtain ⟨x, hx, hnx⟩ := Submodule.Quotient.norm_mk_lt (S := MSub) (y : C0Space ⧸ MSub)
      (div_pos hε hdenom)
    have hy_eq : y = qMk x := hx.symm
    have hval : f y = L x := by
      rw [hy_eq]; rfl
    rw [hval]
    have h1 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := ContinuousLinearMap.le_opNorm L x
    have h2 : ‖L‖ * ‖x‖ ≤ ‖L‖ * (‖y‖ + ε / (‖L‖ + 1)) :=
      mul_le_mul_of_nonneg_left hnx.le (norm_nonneg L)
    have h3 : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε := by
      have hdiv : ‖L‖ / (‖L‖ + 1) ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      calc
        ‖L‖ * (ε / (‖L‖ + 1)) = (‖L‖ / (‖L‖ + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hdiv hε.le
        _ = ε := one_mul ε
    linarith)

lemma liftToX_apply (L : C0Space →L[ℝ] ℝ)
    (hL : MSub ≤ LinearMap.ker (L : C0Space →ₗ[ℝ] ℝ)) (x : C0Space) :
    liftToX L hL (qMk x) = L x := by
  rfl

lemma norm_liftToX_le (L : C0Space →L[ℝ] ℝ)
    (hL : MSub ≤ LinearMap.ker (L : C0Space →ₗ[ℝ] ℝ)) :
    ‖liftToX L hL‖ ≤ ‖L‖ := by
  unfold liftToX
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

noncomputable def zQ (u : Word) : XSpace →L[ℝ] ℝ :=
  liftToX (zFunc u) (iInf_le (fun v : Word => LinearMap.ker (zFunc v : C0Space →ₗ[ℝ] ℝ)) u)

lemma zQ_qMk (u : Word) (x : C0Space) : zQ u (qMk x) = zFunc u x := rfl

lemma norm_zQ_le (u : Word) : ‖zQ u‖ ≤ 6 :=
  (norm_liftToX_le _ _).trans (norm_zFunc_le u)

lemma norm_sum_lift_le {ι : Type*} [Fintype ι]
    (L : ι → (C0Space →L[ℝ] ℝ))
    (hL : ∀ i, MSub ≤ LinearMap.ker (L i : C0Space →ₗ[ℝ] ℝ)) :
    ‖∑ i : ι, liftToX (L i) (hL i)‖ ≤ ‖∑ i : ι, L i‖ := by
  have hker : MSub ≤ LinearMap.ker ((∑ i : ι, L i : C0Space →L[ℝ] ℝ) : C0Space →ₗ[ℝ] ℝ) := by
    intro x hx
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply]
    exact Finset.sum_eq_zero fun i _ => hL i hx
  have heq : (∑ i : ι, liftToX (L i) (hL i)) = liftToX (∑ i : ι, L i) hker := by
    ext y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective MSub y
    change (∑ i : ι, liftToX (L i) (hL i)) (qMk x) = liftToX (∑ i : ι, L i) hker (qMk x)
    rw [sum_apply, liftToX_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ => liftToX_apply _ _ _
  rw [heq]
  exact norm_liftToX_le _ hker

noncomputable def EVec (w : Word) : XSpace := qMk (eVec w)

lemma norm_EVec_le_one (w : Word) : ‖EVec w‖ ≤ 1 := by
  change ‖(Submodule.Quotient.mk (eVec w) : C0Space ⧸ MSub)‖ ≤ 1
  exact (Submodule.Quotient.norm_mk_le MSub (eVec w)).trans (norm_eVec_le_one w)

noncomputable def xVec (u : Word) : XSpace :=
  (1 / 2 : ℝ) • (EVec (u ++ [false]) - EVec (u ++ [true]))

lemma zFunc_eVec_expand (v w : Word) :
    zFunc v (eVec w) =
      (if v ++ [false] = w then (1 : ℝ) else 0)
      - (if v ++ [true] = w then 1 else 0)
      + ∑ a : Bool, ∑ b : Bool, if v ++ [a, b] = w then (1 : ℝ) else 0 := by
  simp only [zFunc, add_apply, sub_apply, sum_apply, fFunc_eVec]

lemma zFunc_x1 (v u : Word) :
    zFunc v ((1 / 2 : ℝ) • (eVec (u ++ [false]) - eVec (u ++ [true]))) = if v = u then 1 else 0 := by
  rw [map_smul, map_sub, smul_eq_mul, zFunc_eVec_expand, zFunc_eVec_expand]
  by_cases hvu : v = u
  · subst hvu
    have hne1 : ∀ a b : Bool, v ++ [a, b] ≠ v ++ [false] := fun a b h => by
      have := congrArg List.length h; simp at this
    have hne2 : ∀ a b : Bool, v ++ [a, b] ≠ v ++ [true] := fun a b h => by
      have := congrArg List.length h; simp at this
    simp [hne1, hne2]
    norm_num
  · rw [if_neg hvu]
    have hf : v ++ [false] ≠ u ++ [false] := fun h => hvu ((List.append_left_inj [false]).mp h)
    have ht : v ++ [true] ≠ u ++ [true] := fun h => hvu ((List.append_left_inj [true]).mp h)
    have hft : v ++ [false] ≠ u ++ [true] := fun h => by
      have := congrArg List.reverse h; simp at this
    have htf : v ++ [true] ≠ u ++ [false] := fun h => by
      have := congrArg List.reverse h; simp at this
    have hsum_eq :
        (∑ a : Bool, ∑ b : Bool, if v ++ [a, b] = u ++ [false] then (1 : ℝ) else 0) =
          ∑ a : Bool, ∑ b : Bool, if v ++ [a, b] = u ++ [true] then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ b : Bool,
          (∑ a : Bool, if v ++ [a, b] = u ++ [false] then (1 : ℝ) else 0) =
            if b = false then (∑ a : Bool, if v ++ [a] = u then (1 : ℝ) else 0) else 0 := by
        intro b
        cases b
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hiff : v ++ [a, false] = u ++ [false] ↔ v ++ [a] = u := by
            have : v ++ [a, false] = (v ++ [a]) ++ [false] := by simp [List.append_assoc]
            rw [this, List.append_left_inj]
          simp [hiff]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : v ++ [a, true] ≠ u ++ [false] := fun h => by
            have := congrArg List.reverse h; simp at this
          simp [hne]
      have hinner2 : ∀ b : Bool,
          (∑ a : Bool, if v ++ [a, b] = u ++ [true] then (1 : ℝ) else 0) =
            if b = true then (∑ a : Bool, if v ++ [a] = u then (1 : ℝ) else 0) else 0 := by
        intro b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : v ++ [a, false] ≠ u ++ [true] := fun h => by
            have := congrArg List.reverse h; simp at this
          simp [hne]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hiff : v ++ [a, true] = u ++ [true] ↔ v ++ [a] = u := by
            have : v ++ [a, true] = (v ++ [a]) ++ [true] := by simp [List.append_assoc]
            rw [this, List.append_left_inj]
          simp [hiff]
      rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_comm,
        Finset.sum_congr rfl fun b _ => hinner2 b]
      simp
    simp only [hf, ht, hft, htf, ↓reduceIte, sub_self, zero_add, hsum_eq, mul_zero]

lemma zFunc_x2 (v u : Word) :
    zFunc v ((1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, eVec (u ++ [a, b])) = if v = u then 1 else 0 := by
  rw [map_smul, map_sum, smul_eq_mul]
  have hterm : ∀ a : Bool,
      zFunc v (∑ b : Bool, eVec (u ++ [a, b])) =
        ∑ b : Bool, ((if v ++ [false] = u ++ [a, b] then (1 : ℝ) else 0)
          - (if v ++ [true] = u ++ [a, b] then 1 else 0)
          + ∑ c : Bool, ∑ d : Bool, if v ++ [c, d] = u ++ [a, b] then (1 : ℝ) else 0) := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => zFunc_eVec_expand v (u ++ [a, b])
  simp_rw [hterm]
  have hcancel : ∀ a : Bool,
      (∑ b : Bool, ((if v ++ [false] = u ++ [a, b] then (1 : ℝ) else 0)
        - (if v ++ [true] = u ++ [a, b] then 1 else 0))) = 0 := by
    intro a
    have h1 : ∀ b : Bool, v ++ [b] = u ++ [a, b] ↔ v = u ++ [a] := by
      intro b
      have : u ++ [a, b] = (u ++ [a]) ++ [b] := by simp [List.append_assoc]
      rw [this, List.append_left_inj]
    have h2 : v ++ [false] ≠ u ++ [a, true] := fun h => by
      have := congrArg List.reverse h; simp at this
    have h3 : v ++ [true] ≠ u ++ [a, false] := fun h => by
      have := congrArg List.reverse h; simp at this
    rw [Fintype.sum_bool]
    simp only [h1, h2, h3, ↓reduceIte]
    ring
  have hsplit :
      (∑ a : Bool, ∑ b : Bool, ((if v ++ [false] = u ++ [a, b] then (1 : ℝ) else 0)
        - (if v ++ [true] = u ++ [a, b] then 1 else 0)
        + ∑ c : Bool, ∑ d : Bool, if v ++ [c, d] = u ++ [a, b] then (1 : ℝ) else 0)) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          if v ++ [c, d] = u ++ [a, b] then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_add_distrib, hcancel a, zero_add]
  rw [hsplit]
  have hcd : ∀ a b c d : Bool, v ++ [c, d] = u ++ [a, b] ↔ (v = u ∧ c = a ∧ d = b) := by
    intro a b c d
    constructor
    · intro h
      have hrev := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at hrev
      have hd : d = b := (List.cons.inj hrev).1
      have hrev2 := (List.cons.inj hrev).2
      have hc : c = a := (List.cons.inj hrev2).1
      have hv : v = u := List.reverse_injective (List.cons.inj hrev2).2
      exact ⟨hv, hc, hd⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp_rw [hcd]
  by_cases hvu : v = u
  · subst hvu
    rw [if_pos rfl]
    simp only [Fintype.sum_bool, true_and, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, and_self, and_false, false_and, add_zero, zero_add]
    norm_num
  · simp [hvu]

lemma xVec_eq_four (u : Word) :
    xVec u = (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, EVec (u ++ [a, b]) := by
  have h1 : xVec u = qMk ((1 / 2 : ℝ) • (eVec (u ++ [false]) - eVec (u ++ [true]))) := by
    simp [xVec, EVec, map_smul, map_sub]
  have h2 : (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, EVec (u ++ [a, b]) =
      qMk ((1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, eVec (u ++ [a, b])) := by
    simp [EVec, map_smul]
  rw [h1, h2]
  change (Submodule.Quotient.mk _ : C0Space ⧸ MSub) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  change _ ∈ ⨅ v : Word, LinearMap.ker (zFunc v : C0Space →ₗ[ℝ] ℝ)
  rw [Submodule.mem_iInf]
  intro v
  rw [LinearMap.mem_ker]
  change zFunc v _ = 0
  rw [map_sub, zFunc_x1, zFunc_x2, sub_self]

lemma zQ_xVec (v u : Word) : zQ v (xVec u) = if v = u then 1 else 0 := by
  have h1 : xVec u = qMk ((1 / 2 : ℝ) • (eVec (u ++ [false]) - eVec (u ++ [true]))) := by
    simp [xVec, EVec, map_smul, map_sub]
  rw [h1, zQ_qMk, zFunc_x1]

lemma norm_xVec_le_one (u : Word) : ‖xVec u‖ ≤ 1 := by
  unfold xVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : ‖EVec (u ++ [false]) - EVec (u ++ [true])‖ ≤ 2 := by
    calc
      ‖EVec (u ++ [false]) - EVec (u ++ [true])‖
          ≤ ‖EVec (u ++ [false])‖ + ‖EVec (u ++ [true])‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_EVec_le_one _) (norm_EVec_le_one _)
      _ = 2 := by norm_num
  linarith

/-! ### 5. Finite trace functionals `β_n(T)` -/

noncomputable def beta (n : ℕ) (T : XSpace →L[ℝ] XSpace) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ u ∈ wordsOfLen n, zQ u (T (xVec u))

lemma beta_id (n : ℕ) : beta n (ContinuousLinearMap.id ℝ XSpace) = 1 := by
  unfold beta
  simp [zQ_xVec, card_wordsOfLen]

lemma zQ_tendsto_zero_of_point (y : XSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ wordsOfLen n, |zQ u y| < δ := by
  classical
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective MSub y
  have htend : Filter.Tendsto (fun m => c0Eval x m) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (toC0 x) (Filter.cocompact ℕ) (nhds 0) :=
      ZeroAtInftyContinuousMapClass.zero_at_infty (toC0 x)
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h0
    exact h0
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M₀, hM₀⟩ := htend (δ / 7) (by linarith)
  let coordLen : ℕ → ℕ := fun m =>
    if h : ∃ c : Coord, enc c = m then blockKeyLen (Classical.choose h).1 else 0
  let N : ℕ := (Finset.range M₀).sup coordLen + 1
  refine ⟨N, fun n hn u hu => ?_⟩
  have hulen : u.length = n := (mem_wordsOfLen u n).mp hu
  have hf_le : ∀ w : Word, N ≤ w.length → |fFunc w x| ≤ δ / 7 := by
    intro w hwlen
    have hcard_pos : (0 : ℝ) < (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    change |(Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
        ∑ ε : BlockWords (blockKey w) → Bool,
          sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)| ≤ δ / 7
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have hsum : |∑ ε : BlockWords (blockKey w) → Bool,
        sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)| ≤
        (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) * (δ / 7) := by
      calc
        |∑ ε : BlockWords (blockKey w) → Bool,
            sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)|
            ≤ ∑ ε : BlockWords (blockKey w) → Bool,
              |sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ε : BlockWords (blockKey w) → Bool, (δ / 7) := by
          refine Finset.sum_le_sum fun ε _ => ?_
          rw [abs_mul, abs_sign, one_mul]
          have hge : M₀ ≤ enc ⟨blockKey w, ε⟩ := by
            by_contra hlt
            push Not at hlt
            have hmem : enc ⟨blockKey w, ε⟩ ∈ Finset.range M₀ := Finset.mem_range.mpr hlt
            have hsup : coordLen (enc ⟨blockKey w, ε⟩) ≤ (Finset.range M₀).sup coordLen :=
              Finset.le_sup hmem
            have hex : ∃ c : Coord, enc c = enc ⟨blockKey w, ε⟩ := ⟨⟨blockKey w, ε⟩, rfl⟩
            have hch : Classical.choose hex = ⟨blockKey w, ε⟩ :=
              enc_injective (Classical.choose_spec hex)
            have hcl : coordLen (enc ⟨blockKey w, ε⟩) = w.length := by
              simp only [coordLen, dif_pos hex, hch, blockKeyLen_blockKey]
            omega
          have hdist := hM₀ (enc ⟨blockKey w, ε⟩) hge
          simpa [Real.dist_eq, sub_zero] using hdist.le
        _ = (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) * (δ / 7) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
          |∑ ε : BlockWords (blockKey w) → Bool,
            sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)|
          ≤ (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
            ((Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) * (δ / 7)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = δ / 7 := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) _
  change |zQ u (qMk x)| < δ
  rw [zQ_qMk]
  have hz_eval : zFunc u x = fFunc (u ++ [false]) x - fFunc (u ++ [true]) x +
      ∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x := by
    simp only [zFunc, add_apply, sub_apply, sum_apply]
  rw [hz_eval]
  have h1 : |fFunc (u ++ [false]) x| ≤ δ / 7 := hf_le _ (by simp [hulen]; omega)
  have h2 : |fFunc (u ++ [true]) x| ≤ δ / 7 := hf_le _ (by simp [hulen]; omega)
  have h3 : |∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x| ≤ 4 * (δ / 7) := by
    calc
      |∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x|
          ≤ ∑ a : Bool, |∑ b : Bool, fFunc (u ++ [a, b]) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Bool, ∑ b : Bool, |fFunc (u ++ [a, b]) x| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Bool, ∑ _b : Bool, (δ / 7) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          hf_le _ (by simp [hulen]; omega)
      _ = 4 * (δ / 7) := by simp; ring
  have htri1 : |fFunc (u ++ [false]) x - fFunc (u ++ [true]) x +
      ∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x| ≤
      |fFunc (u ++ [false]) x - fFunc (u ++ [true]) x| +
      |∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x| := abs_add_le _ _
  have htri2 : |fFunc (u ++ [false]) x - fFunc (u ++ [true]) x| ≤
      |fFunc (u ++ [false]) x| + |fFunc (u ++ [true]) x| := abs_sub _ _
  linarith

lemma beta_tendsto_zero (T : XSpace →L[ℝ] XSpace)
    (hT : FiniteDimensional ℝ (LinearMap.range (T : XSpace →ₗ[ℝ] XSpace))) :
    Filter.Tendsto (fun n => beta n T) Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : Submodule ℝ XSpace := LinearMap.range (T : XSpace →ₗ[ℝ] XSpace)
  have _ : FiniteDimensional ℝ R := hT
  let _ : ProperSpace R := FiniteDimensional.proper ℝ R
  let KT : Set XSpace := (R.subtype : R → XSpace) '' Metric.closedBall (0 : R) ‖T‖
  have hKT_compact : IsCompact KT :=
    (isCompact_closedBall (0 : R) ‖T‖).image continuous_subtype_val
  have hKT_mem : ∀ u : Word, T (xVec u) ∈ KT := by
    intro u
    refine ⟨⟨T (xVec u), ⟨xVec u, rfl⟩⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖T (xVec u)‖ ≤ ‖T‖
    calc
      ‖T (xVec u)‖ ≤ ‖T‖ * ‖xVec u‖ := ContinuousLinearMap.le_opNorm T (xVec u)
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (norm_xVec_le_one u) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  obtain ⟨F, hF_cover⟩ := hKT_compact.elim_finite_subcover
    (fun y : XSpace => Metric.ball y (ε / 13))
    (fun _ => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by linarith)⟩)
  have hNy : ∀ y : XSpace, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ wordsOfLen n, |zQ u y| < ε / 2 :=
    fun y => zQ_tendsto_zero_of_point y (by linarith)
  choose Nf hNf using hNy
  refine ⟨F.sup Nf, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  unfold beta
  rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) n))]
  have hterm : ∀ u ∈ wordsOfLen n, |zQ u (T (xVec u))| ≤ 6 * (ε / 13) + ε / 2 := by
    intro u hu
    have hmem : T (xVec u) ∈ ⋃ y ∈ F, Metric.ball y (ε / 13) := hF_cover (hKT_mem u)
    rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyF, hyball⟩
    have hdist : ‖T (xVec u) - y‖ < ε / 13 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hyball
    have h1 : |zQ u (T (xVec u) - y)| ≤ 6 * (ε / 13) := by
      calc
        |zQ u (T (xVec u) - y)| ≤ ‖zQ u‖ * ‖T (xVec u) - y‖ := by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (zQ u) (T (xVec u) - y)
        _ ≤ 6 * (ε / 13) := mul_le_mul (norm_zQ_le u) hdist.le (norm_nonneg _) (by norm_num)
    have h2 : |zQ u y| < ε / 2 := hNf y n ((Finset.le_sup hyF).trans hn) u hu
    have hsplit : zQ u (T (xVec u)) = zQ u (T (xVec u) - y) + zQ u y := by
      rw [map_sub]; ring
    rw [hsplit]
    linarith [abs_add_le (zQ u (T (xVec u) - y)) (zQ u y)]
  have hsum : |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))| ≤
      (2 : ℝ) ^ n * (6 * (ε / 13) + ε / 2) := by
    calc
      |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))|
          ≤ ∑ u ∈ wordsOfLen n, |zQ u (T (xVec u))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ wordsOfLen n, (6 * (ε / 13) + ε / 2) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ n * (6 * (ε / 13) + ε / 2) := by
        rw [Finset.sum_const, card_wordsOfLen, nsmul_eq_mul]
        push_cast
        rfl
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hle : ((2 : ℝ) ^ n)⁻¹ * |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))| ≤
      6 * (ε / 13) + ε / 2 := by
    calc
      ((2 : ℝ) ^ n)⁻¹ * |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))|
          ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (6 * (ε / 13) + ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpow_pos.le)
      _ = 6 * (ε / 13) + ε / 2 := inv_mul_cancel_left₀ (ne_of_gt hpow_pos) _
  linarith

/-! ### 6. Cancellation, groups, slots, and level estimate (§3) -/

noncomputable def hFunc (u : Word) (a b : Bool) : C0Space →L[ℝ] ℝ :=
  zFunc u - bitSign b • zFunc (u ++ [a])

noncomputable def hQ (u : Word) (a b : Bool) : XSpace →L[ℝ] ℝ :=
  zQ u - bitSign b • zQ (u ++ [a])

lemma sum_wordsOfLen_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (F : Word → α) :
    ∑ v ∈ wordsOfLen (n + 1), F v =
      ∑ u ∈ wordsOfLen n, ∑ a : Bool, F (u ++ [a]) := by
  have hdisj : Disjoint ((wordsOfLen n).image (fun u => u ++ [false]))
      ((wordsOfLen n).image (fun u => u ++ [true])) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
    have := congrArg List.reverse heq
    simp at this
  have hinj_f : Function.Injective (fun u : Word => u ++ [false]) := fun _ _ h =>
    (List.append_left_inj [false]).mp h
  have hinj_t : Function.Injective (fun u : Word => u ++ [true]) := fun _ _ h =>
    (List.append_left_inj [true]).mp h
  change ∑ v ∈ (wordsOfLen n).image (fun u => u ++ [false]) ∪
      (wordsOfLen n).image (fun u => u ++ [true]), F v = _
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj_f h),
    Finset.sum_image (fun _ _ _ _ h => hinj_t h), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [add_comm]

lemma beta_sub_beta_succ (n : ℕ) (T : XSpace →L[ℝ] XSpace) :
    beta n T - beta (n + 1) T =
      ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (T (EVec (u ++ [a, b]))) := by
  have hbeta_n : beta n T = ((2 : ℝ) ^ (n + 2))⁻¹ *
      ∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, zQ u (T (EVec (u ++ [a, b]))) := by
    unfold beta
    have hterm : ∀ u ∈ wordsOfLen n,
        zQ u (T (xVec u)) = (1 / 4 : ℝ) * ∑ a : Bool, ∑ b : Bool, zQ u (T (EVec (u ++ [a, b]))) := by
      intro u _
      rw [xVec_eq_four u, map_smul, map_smul, smul_eq_mul, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [pow_add]
    norm_num
    ring
  have hbeta_succ : beta (n + 1) T = ((2 : ℝ) ^ (n + 2))⁻¹ *
      ∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool,
        bitSign b * zQ (u ++ [a]) (T (EVec (u ++ [a, b]))) := by
    unfold beta
    rw [sum_wordsOfLen_succ]
    have hterm : ∀ u ∈ wordsOfLen n,
        (∑ a : Bool, zQ (u ++ [a]) (T (xVec (u ++ [a])))) =
          (1 / 2 : ℝ) * ∑ a : Bool, ∑ b : Bool,
            bitSign b * zQ (u ++ [a]) (T (EVec (u ++ [a, b]))) := by
      intro u _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hx : xVec (u ++ [a]) = (1 / 2 : ℝ) • (EVec (u ++ [a, false]) - EVec (u ++ [a, true])) := by
        simp [xVec, List.append_assoc]
      rw [hx, map_smul, map_smul, smul_eq_mul, map_sub, map_sub]
      simp [bitSign]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [pow_succ, pow_succ]
    ring
  rw [hbeta_n, hbeta_succ, ← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [hQ]

def freePos (n : ℕ) (a b : Bool) : Finset ℕ :=
  (Finset.range (n - 1)).filter (fun i => i % 8 = residue (n + 2) a b)

def fixedPos (n : ℕ) (a b : Bool) : Finset ℕ :=
  (Finset.range n).filter (fun i => i ∉ freePos n a b)

def mkWord (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (ξ : freePos n a b → Bool) : Word :=
  List.ofFn fun i : Fin n =>
    if h : (i : ℕ) ∈ freePos n a b then ξ ⟨i, h⟩
    else g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, h⟩⟩

lemma mkWord_length (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (ξ : freePos n a b → Bool) :
    (mkWord n a b g ξ).length = n := by
  simp [mkWord]

lemma mkWord_getD (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (ξ : freePos n a b → Bool) (i : ℕ) (hi : i < n) :
    (mkWord n a b g ξ).getD i false =
      if h : i ∈ freePos n a b then ξ ⟨i, h⟩
      else g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩⟩ := by
  simp [mkWord, List.getD_eq_getElem?_getD, hi]

lemma getD_append_left (u v : Word) (i : ℕ) (hi : i < u.length) :
    (u ++ v).getD i false = u.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right (u v : Word) (i : ℕ) (hi : u.length ≤ i) :
    (u ++ v).getD i false = v.getD (i - u.length) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma mkWord_injective (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool) :
    Function.Injective (mkWord n a b g) := by
  intro ξ₁ ξ₂ h
  funext ⟨i, hi⟩
  have hi_lt : i < n := by
    have h1 := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_range] at h1
    omega
  have hget := congrArg (fun w : Word => w.getD i false) h
  rw [mkWord_getD n a b g ξ₁ i hi_lt, mkWord_getD n a b g ξ₂ i hi_lt, dif_pos hi, dif_pos hi] at hget
  exact hget

noncomputable def groupVec (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) : XSpace :=
  ∑ ξ : freePos n a b → Bool, sign (η ξ) • EVec (mkWord n a b g ξ ++ [a, b])

lemma group_words_distinct_blocks (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool) :
    Function.Injective (fun ξ : freePos n a b → Bool =>
      blockKey (mkWord n a b g ξ ++ [a, b])) := by
  intro ξ₁ ξ₂ hkey
  set w₁ := mkWord n a b g ξ₁ ++ [a, b]
  set w₂ := mkWord n a b g ξ₂ ++ [a, b]
  have hl₁ : w₁.length = n + 2 := by simp [w₁, mkWord_length]
  have hl₂ : w₂.length = n + 2 := by simp [w₂, mkWord_length]
  have hnotlt₁ : ¬ w₁.length < 2 := by omega
  have hnotlt₂ : ¬ w₂.length < 2 := by omega
  have ha₁ : w₁.getD (w₁.length - 2) false = a := by
    rw [hl₁]
    simp [w₁, mkWord_length]
  have hb₁ : w₁.getD (w₁.length - 1) false = b := by
    rw [hl₁]
    simp [w₁, mkWord_length]
  have ha₂ : w₂.getD (w₂.length - 2) false = a := by
    rw [hl₂]
    simp [w₂, mkWord_length]
  have hb₂ : w₂.getD (w₂.length - 1) false = b := by
    rw [hl₂]
    simp [w₂, mkWord_length]
  have hsb : sampleBits w₁ (residue (n + 2) a b) = sampleBits w₂ (residue (n + 2) a b) := by
    dsimp only at hkey
    change blockKey w₁ = blockKey w₂ at hkey
    unfold blockKey at hkey
    rw [if_neg hnotlt₁, if_neg hnotlt₂] at hkey
    dsimp only at hkey
    rw [ha₁, hb₁, ha₂, hb₂, hl₁, hl₂] at hkey
    exact (BlockKey.normal.inj hkey).2.2.2
  unfold sampleBits at hsb
  rw [hl₁, hl₂] at hsb
  have hmap := List.map_eq_map_iff.mp hsb
  funext ⟨i, hi⟩
  have hi_mem := Finset.mem_filter.mp hi
  have hi_lt_n1 : i < n - 1 := Finset.mem_range.mp hi_mem.1
  have hi_lt : i < n := by omega
  have hi_mod : i % 8 = residue (n + 2) a b := hi_mem.2
  have hi_in : i ∈ (List.range (n + 2 - 2)).filter (fun j => j % 8 = residue (n + 2) a b) := by
    simp [List.mem_filter, List.mem_range, hi_lt, hi_mod]
  have hget := hmap i hi_in
  have hget₁ : w₁.getD i false = ξ₁ ⟨i, hi⟩ := by
    rw [getD_append_left (mkWord n a b g ξ₁) [a, b] i (by rw [mkWord_length]; exact hi_lt),
      mkWord_getD n a b g ξ₁ i hi_lt, dif_pos hi]
  have hget₂ : w₂.getD i false = ξ₂ ⟨i, hi⟩ := by
    rw [getD_append_left (mkWord n a b g ξ₂) [a, b] i (by rw [mkWord_length]; exact hi_lt),
      mkWord_getD n a b g ξ₂ i hi_lt, dif_pos hi]
  rw [hget₁, hget₂] at hget
  exact hget

lemma norm_groupVec_le_one (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) :
    ‖groupVec n a b g η‖ ≤ 1 := by
  have hq : groupVec n a b g η =
      qMk (∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b])) := by
    simp [groupVec, EVec, map_sum, map_smul]
  rw [hq]
  have h1 : ‖qMk (∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b]))‖ ≤
      ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b])‖ := by
    have hle := ContinuousLinearMap.le_opNorm qMk
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b]))
    exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) norm_qMk_le_one)
  exact h1.trans (norm_signed_sum_eVec_le_one _ (group_words_distinct_blocks n a b g) η)

lemma slot_same_block (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool) (suf : Word)
    (hsuf : suf.length = 1 ∨ (suf.length = 2 ∧ suf ≠ [a, b]) ∨ suf.length = 3)
    (ξ₁ ξ₂ : freePos n a b → Bool) :
    blockKey (mkWord n a b g ξ₁ ++ suf) = blockKey (mkWord n a b g ξ₂ ++ suf) := by
  set u₁ := mkWord n a b g ξ₁
  set u₂ := mkWord n a b g ξ₂
  set w₁ := u₁ ++ suf
  set w₂ := u₂ ++ suf
  have hu₁ : u₁.length = n := mkWord_length n a b g ξ₁
  have hu₂ : u₂.length = n := mkWord_length n a b g ξ₂
  have hl₁ : w₁.length = n + suf.length := by simp [w₁, hu₁]
  have hl₂ : w₂.length = n + suf.length := by simp [w₂, hu₂]
  by_cases hlt : n + suf.length < 2
  · have hn0 : n = 0 := by omega
    have heq : u₁ = u₂ := List.ext_getElem (by omega) (fun i hi _ => by omega)
    simp [w₁, w₂, heq]
  · have hnotlt₁ : ¬ w₁.length < 2 := by omega
    have hnotlt₂ : ¬ w₂.length < 2 := by omega
    have hbit_eq : ∀ i : ℕ, (i < n → i ∉ freePos n a b) → w₁.getD i false = w₂.getD i false := by
      intro i hi
      by_cases hin : i < n
      · rw [getD_append_left u₁ suf i (by omega), getD_append_left u₂ suf i (by omega),
          mkWord_getD n a b g ξ₁ i hin, mkWord_getD n a b g ξ₂ i hin,
          dif_neg (hi hin), dif_neg (hi hin)]
      · rw [getD_append_right u₁ suf i (by omega), getD_append_right u₂ suf i (by omega), hu₁, hu₂]
    have hlast2 : w₁.getD (n + suf.length - 2) false = w₂.getD (n + suf.length - 2) false := by
      apply hbit_eq
      intro hin hfree
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hfree).1
      omega
    have hlast1 : w₁.getD (n + suf.length - 1) false = w₂.getD (n + suf.length - 1) false := by
      apply hbit_eq
      intro hin hfree
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hfree).1
      omega
    set a' := w₁.getD (n + suf.length - 2) false
    set b' := w₁.getD (n + suf.length - 1) false
    have hres_ne : residue (n + suf.length) a' b' ≠ residue (n + 2) a b := by
      have hres_mod : ∀ (l₁ l₂ : ℕ) (x₁ y₁ x₂ y₂ : Bool), l₁ % 2 ≠ l₂ % 2 →
          residue l₁ x₁ y₁ ≠ residue l₂ x₂ y₂ := by
        intro l₁ l₂ x₁ y₁ x₂ y₂ hpar
        unfold residue
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp <;> omega
      have hres_bits : ∀ (l : ℕ) (x₁ y₁ x₂ y₂ : Bool), ¬ (x₁ = x₂ ∧ y₁ = y₂) →
          residue l x₁ y₁ ≠ residue l x₂ y₂ := by
        intro l x₁ y₁ x₂ y₂ hne
        unfold residue
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all <;> omega
      rcases hsuf with hs1 | ⟨hs2, hsne⟩ | hs3
      · exact hres_mod _ _ a' b' a b (by omega)
      · have ha' : a' = suf.getD 0 false := by
          have : n + suf.length - 2 = n := by omega
          simpa [a', w₁, this, hu₁] using getD_append_right u₁ suf n (by omega)
        have hb' : b' = suf.getD 1 false := by
          have : n + suf.length - 1 = n + 1 := by omega
          simpa [b', w₁, this, hu₁] using getD_append_right u₁ suf (n + 1) (by omega)
        have hsuf_eq : suf = [a', b'] := by
          refine List.ext_getElem (by simp [hs2]) fun i hi _ => ?_
          match i, hi with
          | 0, _ =>
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < suf.length by omega)] using ha'.symm
          | 1, _ =>
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < suf.length by omega)] using hb'.symm
          | _ + 2, hi => omega
        have hab_ne : ¬ (a' = a ∧ b' = b) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hsuf_eq
          exact hsne hsuf_eq
        rw [hs2]
        exact hres_bits (n + 2) a' b' a b hab_ne
      · exact hres_mod _ _ a' b' a b (by omega)
    unfold blockKey
    rw [if_neg hnotlt₁, if_neg hnotlt₂]
    dsimp only
    rw [hl₁, hl₂, ← hlast2, ← hlast1]
    congr 1
    unfold sampleBits
    rw [hl₁, hl₂]
    rw [List.map_eq_map_iff]
    intro i hi
    have hi_mod : i % 8 = residue (n + suf.length) a' b' :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    apply hbit_eq
    intro _ hfree
    have hmod2 : i % 8 = residue (n + 2) a b := (Finset.mem_filter.mp hfree).2
    exact hres_ne (hi_mod.symm.trans hmod2)

lemma hFunc_eq_ten_slots (u : Word) (a b : Bool) :
    hFunc u a b =
      fFunc (u ++ [false])
      + (-1 : ℝ) • fFunc (u ++ [true])
      + fFunc (u ++ [!a, false])
      + fFunc (u ++ [!a, true])
      + fFunc (u ++ [a, !b])
      + fFunc (u ++ [a, !b])
      + (-bitSign b) • fFunc (u ++ [a, false, false])
      + (-bitSign b) • fFunc (u ++ [a, false, true])
      + (-bitSign b) • fFunc (u ++ [a, true, false])
      + (-bitSign b) • fFunc (u ++ [a, true, true]) := by
  ext x
  cases a <;> cases b <;>
    simp [hFunc, zFunc, bitSign, List.append_assoc] <;> ring

lemma norm_signed_slot_le (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool)
    (η : (freePos n a b → Bool) → Bool) (c : ℝ) (hc : |c| = 1) (suf : Word)
    (hsuf : suf.length = 1 ∨ (suf.length = 2 ∧ suf ≠ [a, b]) ∨ suf.length = 3) :
    ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • (c • fFunc (mkWord n a b g ξ ++ suf))‖ ≤
      Real.sqrt (Fintype.card (freePos n a b → Bool)) := by
  have hpull :
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • (c • fFunc (mkWord n a b g ξ ++ suf))) =
        c • ∑ ξ : freePos n a b → Bool, sign (η ξ) • fFunc (mkWord n a b g ξ ++ suf) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by
      rw [smul_smul, smul_smul, mul_comm]
  rw [hpull]
  refine (norm_smul_le c
    (∑ ξ : freePos n a b → Bool, sign (η ξ) • fFunc (mkWord n a b g ξ ++ suf))).trans ?_
  rw [Real.norm_eq_abs, hc, one_mul]
  let ξ₀ : freePos n a b → Bool := fun _ => false
  refine norm_signed_sum_fFunc_le_sqrt (blockKey (mkWord n a b g ξ₀ ++ suf))
    (fun ξ => mkWord n a b g ξ ++ suf) ?_ ?_ η
  · intro ξ₁ ξ₂ h
    exact mkWord_injective n a b g ((List.append_left_inj suf).mp h)
  · intro ξ
    exact slot_same_block n a b g suf hsuf ξ ξ₀

lemma norm_groupH_le (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) :
    ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • hQ (mkWord n a b g ξ) a b‖ ≤
      10 * Real.sqrt (Fintype.card (freePos n a b → Bool)) := by
  have hker : ∀ ξ : freePos n a b → Bool,
      MSub ≤ LinearMap.ker ((sign (η ξ) • hFunc (mkWord n a b g ξ) a b : C0Space →L[ℝ] ℝ) :
        C0Space →ₗ[ℝ] ℝ) := by
    intro ξ x hx
    have h1 : zFunc (mkWord n a b g ξ) x = 0 := by
      have := (Submodule.mem_iInf _).mp hx (mkWord n a b g ξ)
      exact this
    have h2 : zFunc (mkWord n a b g ξ ++ [a]) x = 0 := by
      have := (Submodule.mem_iInf _).mp hx (mkWord n a b g ξ ++ [a])
      exact this
    simp [LinearMap.mem_ker, hFunc, h1, h2]
  have hlift_eq :
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • hQ (mkWord n a b g ξ) a b) =
        ∑ ξ : freePos n a b → Bool,
          liftToX (sign (η ξ) • hFunc (mkWord n a b g ξ) a b) (hker ξ) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    ext y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective MSub y
    change (sign (η ξ) • hQ (mkWord n a b g ξ) a b) (qMk x) =
      liftToX (sign (η ξ) • hFunc (mkWord n a b g ξ) a b) (hker ξ) (qMk x)
    rw [liftToX_apply]
    simp [hQ, hFunc, zQ_qMk]
  rw [hlift_eq]
  refine (norm_sum_lift_le _ hker).trans ?_
  set m := Fintype.card (freePos n a b → Bool)
  have hslot : ∀ (c : ℝ) (hc : |c| = 1) (suf : Word)
      (hsuf : suf.length = 1 ∨ (suf.length = 2 ∧ suf ≠ [a, b]) ∨ suf.length = 3),
      ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • (c • fFunc (mkWord n a b g ξ ++ suf))‖ ≤
        Real.sqrt m := fun c hc suf hsuf => norm_signed_slot_le n a b g η c hc suf hsuf
  have hsplit :
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • hFunc (mkWord n a b g ξ) a b) =
        (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [false])))
        + (∑ ξ, sign (η ξ) • ((-1 : ℝ) • fFunc (mkWord n a b g ξ ++ [true])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [!a, false])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [!a, true])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [a, !b])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [a, !b])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, false, false])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, false, true])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, true, false])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, true, true]))) := by
    simp_rw [hFunc_eq_ten_slots, smul_add, Finset.sum_add_distrib, one_smul]
  rw [hsplit]
  have h1 := hslot 1 (by norm_num) [false] (Or.inl rfl)
  have h2 := hslot (-1) (by norm_num) [true] (Or.inl rfl)
  have h3 := hslot 1 (by norm_num) [!a, false] (Or.inr (Or.inl ⟨rfl, by cases a <;> simp⟩))
  have h4 := hslot 1 (by norm_num) [!a, true] (Or.inr (Or.inl ⟨rfl, by cases a <;> simp⟩))
  have h5 := hslot 1 (by norm_num) [a, !b] (Or.inr (Or.inl ⟨rfl, by cases b <;> simp⟩))
  have h6 := hslot 1 (by norm_num) [a, !b] (Or.inr (Or.inl ⟨rfl, by cases b <;> simp⟩))
  have h7 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, false, false] (Or.inr (Or.inr rfl))
  have h8 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, false, true] (Or.inr (Or.inr rfl))
  have h9 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, true, false] (Or.inr (Or.inr rfl))
  have h10 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, true, true] (Or.inr (Or.inr rfl))
  have htri : ∀ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C0Space →L[ℝ] ℝ),
      ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀‖ ≤
        ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ + ‖x₇‖ + ‖x₈‖ + ‖x₉‖ + ‖x₁₀‖ := by
    intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀
    linarith [norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉) x₁₀,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈) x₉,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇) x₈,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆,
      norm_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      norm_add_le (x₁ + x₂ + x₃) x₄,
      norm_add_le (x₁ + x₂) x₃,
      norm_add_le x₁ x₂]
  exact (htri _ _ _ _ _ _ _ _ _ _).trans (by linarith)

noncomputable def FSet (n : ℕ) : Finset XSpace := by
  classical
  exact Finset.univ.biUnion fun a : Bool =>
    Finset.univ.biUnion fun b : Bool =>
      Finset.univ.biUnion fun g : fixedPos n a b → Bool =>
        Finset.univ.image fun η : (freePos n a b → Bool) → Bool => groupVec n a b g η

lemma groupVec_mem_FSet (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) :
    groupVec n a b g η ∈ FSet n := by
  classical
  simp only [FSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨a, b, g, η, rfl⟩

noncomputable def rConst : ℝ := (Real.sqrt (Real.sqrt 2))⁻¹

noncomputable def sScale (n : ℕ) : ℝ := rConst ^ (n / 8)

lemma rConst_pos : 0 < rConst := by
  unfold rConst
  positivity

lemma rConst_lt_one : rConst < 1 := by
  unfold rConst
  have h1 : (1 : ℝ) < Real.sqrt (Real.sqrt 2) := by
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h2
  exact inv_lt_one_of_one_lt₀ h1

lemma sScale_pos (n : ℕ) : 0 < sScale n := pow_pos rConst_pos _

lemma rConst_sq : rConst ^ 2 = (Real.sqrt 2)⁻¹ := by
  unfold rConst
  rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]

lemma rConst_pow_four : rConst ^ 4 = (2 : ℝ)⁻¹ := by
  have h : rConst ^ 4 = (rConst ^ 2) ^ 2 := by ring
  rw [h, rConst_sq, inv_pow, Real.sq_sqrt (by norm_num)]

def mkWordEquiv (n : ℕ) (a b : Bool) :
    (fixedPos n a b → Bool) × (freePos n a b → Bool) ≃ { u : Word // u ∈ wordsOfLen n } where
  toFun p := ⟨mkWord n a b p.1 p.2, (mem_wordsOfLen _ _).mpr (mkWord_length n a b p.1 p.2)⟩
  invFun u := (fun i => u.1.getD i.1 false, fun i => u.1.getD i.1 false)
  left_inv p := by
    ext i
    · have hi_lt : (i : ℕ) < n := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
      have hi_not : (i : ℕ) ∉ freePos n a b := (Finset.mem_filter.mp i.2).2
      change (mkWord n a b p.1 p.2).getD i.1 false = p.1 i
      rw [mkWord_getD n a b p.1 p.2 i.1 hi_lt, dif_neg hi_not]
    · have hi_lt : (i : ℕ) < n := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
        omega
      change (mkWord n a b p.1 p.2).getD i.1 false = p.2 i
      rw [mkWord_getD n a b p.1 p.2 i.1 hi_lt, dif_pos i.2]
  right_inv u := by
    apply Subtype.ext
    have hu_len : u.1.length = n := (mem_wordsOfLen u.1 n).mp u.2
    refine List.ext_getElem (by rw [mkWord_length, hu_len]) fun i hi _ => ?_
    have hi_lt : i < n := by rwa [mkWord_length] at hi
    have h1 : (mkWord n a b (fun j => u.1.getD j.1 false) (fun j => u.1.getD j.1 false)).getD i false =
        u.1.getD i false := by
      rw [mkWord_getD n a b _ _ i hi_lt]
      split_ifs <;> rfl
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < u.1.length by omega)] at h1
    simpa using h1

lemma freePos_card_add_one_ge (n : ℕ) (a b : Bool) :
    n / 8 ≤ (freePos n a b).card + 1 := by
  set r := residue (n + 2) a b
  have hr : r < 8 := by
    unfold r residue
    cases a <;> cases b <;> simp <;> omega
  let S := (Finset.range (n / 8 - 1)).image (fun j => 8 * j + r)
  have hsub : S ⊆ freePos n a b := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    simp only [freePos, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · omega
    · show (8 * j + r) % 8 = r
      omega
  have hcard : S.card = n / 8 - 1 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by omega), Finset.card_range]
  have hle : n / 8 - 1 ≤ (freePos n a b).card := hcard ▸ Finset.card_le_card hsub
  omega

lemma abs_beta_sub_succ_le (n : ℕ) (S : XSpace →L[ℝ] XSpace) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ y ∈ FSet n, ‖S (sScale n • y)‖ ≤ M) :
    |beta n S - beta (n + 1) S| ≤ 10 * Real.sqrt 2 * sScale n * M := by
  rw [beta_sub_beta_succ, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _))]
  have hpair : ∀ a b : Bool,
      |∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))| ≤
        (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) := by
    intro a b
    have hrew :
        (∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))) =
          ∑ g : fixedPos n a b → Bool, ∑ ξ : freePos n a b → Bool,
            hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b]))) := by
      rw [← Finset.sum_coe_sort (wordsOfLen n)]
      rw [← Equiv.sum_comp (mkWordEquiv n a b)]
      rw [Fintype.sum_prod_type]
      rfl
    rw [hrew]
    set m : ℕ := Fintype.card (freePos n a b → Bool)
    set numG : ℕ := Fintype.card (fixedPos n a b → Bool)
    have hprod_card : numG * m = 2 ^ n := by
      have h1 := Fintype.card_congr (mkWordEquiv n a b)
      rw [Fintype.card_prod, Fintype.card_coe, card_wordsOfLen] at h1
      exact h1
    have hgroup_le : ∀ g : fixedPos n a b → Bool,
        |∑ ξ : freePos n a b → Bool,
            hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))| ≤
          (10 * Real.sqrt m) * ((sScale n)⁻¹ * M) := by
      intro g
      refine abs_sum_le_of_bounds
        (fun ξ => EVec (mkWord n a b g ξ ++ [a, b]))
        (fun ξ => hQ (mkWord n a b g ξ) a b)
        S (by positivity)
        (fun η => norm_groupH_le n a b g η)
        (fun η => ?_)
      have hmem := groupVec_mem_FSet n a b g η
      have hbd := hS _ hmem
      have hspos := sScale_pos n
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hspos] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hspos.le)
      rwa [inv_mul_cancel_left₀ (ne_of_gt hspos)] at hmul
    have hsum_le :
        |∑ g : fixedPos n a b → Bool, ∑ ξ : freePos n a b → Bool,
            hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))| ≤
          (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) := by
      calc
        |∑ g, ∑ ξ, hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))|
            ≤ ∑ g, |∑ ξ, hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _g : fixedPos n a b → Bool, ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) :=
          Finset.sum_le_sum fun g _ => hgroup_le g
        _ = (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) := by
          simp [numG, Finset.sum_const, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hm_ge : (2 : ℝ) ^ (n / 8) ≤ 2 * (m : ℝ) := by
      have hm_eq : m = 2 ^ (freePos n a b).card := by
        simp [m, Fintype.card_bool]
      rw [hm_eq]
      have hpow : (2 : ℕ) ^ (n / 8) ≤ 2 ^ ((freePos n a b).card + 1) :=
        Nat.pow_le_pow_right (by norm_num) (freePos_card_add_one_ge n a b)
      have hpow' : (2 : ℝ) ^ (n / 8) ≤ (2 : ℝ) ^ ((freePos n a b).card + 1) := by
        exact_mod_cast hpow
      rw [pow_succ'] at hpow'
      simpa using hpow'
    have hinv_sqrt_m : (Real.sqrt m)⁻¹ ≤ Real.sqrt 2 * (sScale n) ^ 2 := by
      have hsq_eq : (Real.sqrt 2 * (sScale n) ^ 2) ^ 2 = 2 * ((2 : ℝ) ^ (n / 8))⁻¹ := by
        have h4 : ((sScale n) ^ 2) ^ 2 = ((2 : ℝ) ^ (n / 8))⁻¹ := by
          unfold sScale
          rw [← pow_mul, ← pow_mul, mul_comm (n / 8), pow_mul, rConst_pow_four, inv_pow]
        rw [mul_pow, Real.sq_sqrt (by norm_num), h4]
      have hsq_le : ((Real.sqrt m)⁻¹) ^ 2 ≤ (Real.sqrt 2 * (sScale n) ^ 2) ^ 2 := by
        rw [hsq_eq, inv_pow, Real.sq_sqrt hm_pos.le]
        rw [inv_le_iff_one_le_mul₀ hm_pos]
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 8) := pow_pos (by norm_num) _
        have hmul := mul_le_mul_of_nonneg_left hm_ge (inv_nonneg.mpr h2pow_pos.le)
        rw [inv_mul_cancel₀ (ne_of_gt h2pow_pos)] at hmul
        linarith
      have hnonneg1 : 0 ≤ (Real.sqrt m)⁻¹ := inv_nonneg.mpr hsqrt_m_pos.le
      have hnonneg2 : 0 ≤ Real.sqrt 2 * (sScale n) ^ 2 := by positivity
      calc
        (Real.sqrt m)⁻¹ = Real.sqrt (((Real.sqrt m)⁻¹) ^ 2) := (Real.sqrt_sq hnonneg1).symm
        _ ≤ Real.sqrt ((Real.sqrt 2 * (sScale n) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt 2 * (sScale n) ^ 2 := Real.sqrt_sq hnonneg2
    have hnumG_sqrt : (numG : ℝ) * Real.sqrt m = (2 : ℝ) ^ n * (Real.sqrt m)⁻¹ := by
      have hprod_real : (numG : ℝ) * (m : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hprod_card
      have hmsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc
        (numG : ℝ) * Real.sqrt m
            = (numG : ℝ) * (Real.sqrt m * Real.sqrt m) * (Real.sqrt m)⁻¹ := by
          field_simp [ne_of_gt hsqrt_m_pos]
        _ = ((numG : ℝ) * (m : ℝ)) * (Real.sqrt m)⁻¹ := by rw [hmsq]
        _ = (2 : ℝ) ^ n * (Real.sqrt m)⁻¹ := by rw [hprod_real]
    have hbound2 :
        (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) ≤
          (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) := by
      have hrew2 :
          (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) =
            ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt m)⁻¹ := by
        calc
          (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M))
              = ((numG : ℝ) * Real.sqrt m) * (10 * ((sScale n)⁻¹ * M)) := by ring
          _ = ((2 : ℝ) ^ n * (Real.sqrt m)⁻¹) * (10 * ((sScale n)⁻¹ * M)) := by rw [hnumG_sqrt]
          _ = ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt m)⁻¹ := by ring
      rw [hrew2]
      have hcoeff_nonneg : 0 ≤ (2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M)) := by
        have := (sScale_pos n).le
        positivity
      calc
        ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt m)⁻¹
            ≤ ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt 2 * (sScale n) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_sqrt_m hcoeff_nonneg
        _ = (2 : ℝ) ^ n * (10 * Real.sqrt 2 * ((sScale n)⁻¹ * (sScale n) ^ 2) * M) := by ring
        _ = (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) := by
          have hsne : sScale n ≠ 0 := ne_of_gt (sScale_pos n)
          have : (sScale n)⁻¹ * (sScale n) ^ 2 = sScale n := by field_simp [hsne]
          rw [this]
    exact hsum_le.trans hbound2
  have hsum_all :
      |∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (S (EVec (u ++ [a, b])))| ≤
        (2 : ℝ) ^ (n + 2) * (10 * Real.sqrt 2 * sScale n * M) := by
    have hswap :
        (∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (S (EVec (u ++ [a, b])))) =
          ∑ a : Bool, ∑ b : Bool, ∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b]))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap]
    calc
      |∑ a : Bool, ∑ b : Bool, ∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))|
          ≤ ∑ a : Bool, |∑ b : Bool, ∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Bool, ∑ b : Bool, |∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Bool, ∑ _b : Bool, (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
      _ = (2 : ℝ) ^ (n + 2) * (10 * Real.sqrt 2 * sScale n * M) := by
        simp [pow_add]
        ring
  calc
    ((2 : ℝ) ^ (n + 2))⁻¹ *
        |∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (S (EVec (u ++ [a, b])))|
        ≤ ((2 : ℝ) ^ (n + 2))⁻¹ * ((2 : ℝ) ^ (n + 2) * (10 * Real.sqrt 2 * sScale n * M)) :=
      mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
    _ = 10 * Real.sqrt 2 * sScale n * M :=
      inv_mul_cancel_left₀ (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) _)) _

/-! ### 7. Explicit compact obstruction `K` and final contradiction (§4) -/

noncomputable def KSet : Set XSpace :=
  {0, xVec []} ∪ ⋃ n : ℕ, (fun y => sScale n • y) '' (FSet n : Set XSpace)

lemma norm_le_one_of_mem_FSet (n : ℕ) {y : XSpace} (hy : y ∈ FSet n) : ‖y‖ ≤ 1 := by
  classical
  simp only [FSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hy
  rcases hy with ⟨a, b, g, η, rfl⟩
  exact norm_groupVec_le_one n a b g η

lemma sScale_tendsto_zero : Filter.Tendsto sScale Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ => rConst ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one rConst_pos.le rConst_lt_one
  have hdiv : Filter.Tendsto (fun n : ℕ => n / 8) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro k
    exact ⟨8 * k, fun n hn => by omega⟩
  exact hpow.comp hdiv

lemma isCompact_KSet : IsCompact KSet := by
  let A : ℕ → Set XSpace := fun n => (fun y => sScale n • y) '' (FSet n : Set XSpace)
  have hK_eq : KSet = {xVec []} ∪ ({0} ∪ ⋃ n : ℕ, A n) := by
    unfold KSet
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, A]
    tauto
  rw [hK_eq]
  refine isCompact_singleton.union ?_
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcover
  have h0_mem : (0 : XSpace) ∈ ⋃ i : ι, U i :=
    hcover (Or.inl rfl)
  rcases Set.mem_iUnion.mp h0_mem with ⟨i₀, hi₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU i₀) 0 hi₀
  have htend := Metric.tendsto_atTop.mp sScale_tendsto_zero ε hε
  obtain ⟨N, hN⟩ := htend
  have hfin_compact : IsCompact (⋃ n ∈ Finset.range N, A n) := by
    refine (Finset.range N).isCompact_biUnion fun n _ => ?_
    exact ((FSet n).finite_toSet.image _).isCompact
  have hfin_cover : (⋃ n ∈ Finset.range N, A n) ⊆ ⋃ i : ι, U i := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨n, _, hxn⟩
    exact hcover (Or.inr (Set.mem_iUnion.mpr ⟨n, hxn⟩))
  obtain ⟨t, ht⟩ := hfin_compact.elim_finite_subcover U hU hfin_cover
  classical
  refine ⟨insert i₀ t, ?_⟩
  intro x hx
  rcases hx with rfl | huni
  · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
  · rcases Set.mem_iUnion.mp huni with ⟨n, hxn⟩
    by_cases hn : n < N
    · have hxfin : x ∈ ⋃ m ∈ Finset.range N, A m :=
        Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hxn⟩
      rcases Set.mem_iUnion₂.mp (ht hxfin) with ⟨i, hit, hxi⟩
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hxi⟩
    · have hge : N ≤ n := Nat.le_of_not_lt hn
      rcases hxn with ⟨y, hyF, rfl⟩
      have hs_lt : sScale n < ε := by
        have h1 := hN n hge
        simpa [Real.dist_eq, sub_zero, abs_of_pos (sScale_pos n)] using h1
      have hnorm : ‖sScale n • y‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sScale_pos n)]
        have hy1 : ‖y‖ ≤ 1 := norm_le_one_of_mem_FSet n hyF
        have hmul : sScale n * ‖y‖ ≤ sScale n * 1 :=
          mul_le_mul_of_nonneg_left hy1 (sScale_pos n).le
        linarith
      have hmem_ball : sScale n • y ∈ Metric.ball (0 : XSpace) ε := by
        simpa [Metric.mem_ball, dist_zero_right] using hnorm
      exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hball hmem_ball⟩

noncomputable def CConst : ℝ := 6 + 80 * Real.sqrt 2 / (1 - rConst)

lemma CConst_pos : 0 < CConst := by
  unfold CConst
  have h1 : 0 < 1 - rConst := sub_pos.mpr rConst_lt_one
  positivity

lemma sum_sScale_eight_mul (N : ℕ) :
    ∑ n ∈ Finset.range (8 * N), sScale n = 8 * ∑ k ∈ Finset.range N, rConst ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.range (8 * (N + 1)) = Finset.range (8 * N) ∪
        (Finset.range 8).image (fun j => 8 * N + j) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hm
        by_cases hlt : m < 8 * N
        · exact Or.inl hlt
        · right
          refine ⟨m - 8 * N, by omega, by omega⟩
      · rintro (hlt | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (8 * N))
        ((Finset.range 8).image (fun j => 8 * N + j)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      rcases Finset.mem_image.mp hm2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hdisj, ih,
      Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
    have hblk : ∀ j ∈ Finset.range 8, sScale (8 * N + j) = rConst ^ N := by
      intro j hj
      rw [Finset.mem_range] at hj
      unfold sScale
      have : (8 * N + j) / 8 = N := by omega
      rw [this]
    rw [Finset.sum_congr rfl hblk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_succ]
    ring

lemma sum_sScale_le (N : ℕ) : ∑ n ∈ Finset.range N, sScale n ≤ 8 / (1 - rConst) := by
  have hsub : Finset.range N ⊆ Finset.range (8 * N) :=
    Finset.range_mono (by omega)
  have hle1 : ∑ n ∈ Finset.range N, sScale n ≤ ∑ n ∈ Finset.range (8 * N), sScale n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => (sScale_pos n).le)
  rw [sum_sScale_eight_mul] at hle1
  have hgeom : ∑ k ∈ Finset.range N, rConst ^ k = (1 - rConst ^ N) / (1 - rConst) := by
    have h1 := geom_sum_eq (ne_of_lt rConst_lt_one) N
    have hne : rConst - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt rConst_lt_one)
    have hne2 : 1 - rConst ≠ 0 := sub_ne_zero.mpr (ne_of_gt rConst_lt_one)
    rw [h1]
    field_simp [hne, hne2]
    ring
  have hdenom : 0 < 1 - rConst := sub_pos.mpr rConst_lt_one
  have hgeom_le : ∑ k ∈ Finset.range N, rConst ^ k ≤ 1 / (1 - rConst) := by
    rw [hgeom]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg rConst_pos.le N]) hdenom.le
  calc
    ∑ n ∈ Finset.range N, sScale n ≤ 8 * ∑ k ∈ Finset.range N, rConst ^ k := hle1
    _ ≤ 8 * (1 / (1 - rConst)) := mul_le_mul_of_nonneg_left hgeom_le (by norm_num)
    _ = 8 / (1 - rConst) := by ring

lemma abs_beta_le_const_mul (S : XSpace →L[ℝ] XSpace) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ y ∈ KSet, ‖S y‖ ≤ M) (N : ℕ) :
    |beta N S| ≤ CConst * M := by
  have hbeta0 : |beta 0 S| ≤ 6 * M := by
    have h0 : beta 0 S = zQ [] (S (xVec [])) := by
      simp [beta, wordsOfLen]
    rw [h0]
    have hxmem : xVec [] ∈ KSet := Or.inl (by simp)
    calc
      |zQ [] (S (xVec []))| ≤ ‖zQ []‖ * ‖S (xVec [])‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (zQ []) (S (xVec []))
      _ ≤ 6 * M := mul_le_mul (norm_zQ_le []) (hS _ hxmem) (norm_nonneg _) (by norm_num)
  have hteles : beta 0 S - beta N S = ∑ n ∈ Finset.range N, (beta n S - beta (n + 1) S) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hdiff : |beta N S| ≤ |beta 0 S| + ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S| := by
    have heq : beta N S = beta 0 S - (beta 0 S - beta N S) := by ring
    calc
      |beta N S| = |beta 0 S - (beta 0 S - beta N S)| := by rw [← heq]
      _ ≤ |beta 0 S| + |beta 0 S - beta N S| := abs_sub _ _
      _ = |beta 0 S| + |∑ n ∈ Finset.range N, (beta n S - beta (n + 1) S)| := by rw [hteles]
      _ ≤ |beta 0 S| + ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
  have hstep : ∀ n ∈ Finset.range N,
      |beta n S - beta (n + 1) S| ≤ 10 * Real.sqrt 2 * sScale n * M := by
    intro n _
    refine abs_beta_sub_succ_le n S hM fun y hy => ?_
    exact hS _ (Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨y, hy, rfl⟩⟩))
  have hsum_step : ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S| ≤
      (80 * Real.sqrt 2 / (1 - rConst)) * M := by
    calc
      ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S|
          ≤ ∑ n ∈ Finset.range N, (10 * Real.sqrt 2 * sScale n * M) :=
        Finset.sum_le_sum hstep
      _ = (10 * Real.sqrt 2 * M) * ∑ n ∈ Finset.range N, sScale n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (10 * Real.sqrt 2 * M) * (8 / (1 - rConst)) :=
        mul_le_mul_of_nonneg_left (sum_sScale_le N) (by positivity)
      _ = (80 * Real.sqrt 2 / (1 - rConst)) * M := by ring
  unfold CConst
  linarith

end MO212566

open OMA.S_mo_356663

universe u v w

namespace P356663

/-- Approximation property, in the form of the conclusion of `main` minus the norm bound. -/
def AP (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε > (0 : ℝ), ∃ S : X →L[𝕜] X,
    FiniteDimensional 𝕜 S.toLinearMap.range ∧ ∀ x ∈ K, ‖S x - x‖ < ε

/-- Bounded approximation property, verbatim the conclusion of `main`. -/
def BAP (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ K : Set X, IsCompact K → ∀ ε > (0 : ℝ),
    ∃ S : X →L[𝕜] X, FiniteDimensional 𝕜 S.toLinearMap.range ∧
      ‖S‖ ≤ B ∧ ∀ x ∈ K, ‖S x - x‖ < ε

/-- Weakly compact sets are norm compact. -/
def WCC (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ K : Set X, IsCompact (toWeakSpace 𝕜 X '' K) → IsCompact K

section Transfer

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {X' : Type v} [NormedAddCommGroup X'] [NormedSpace ℝ X']

theorem fd_range_comp (S : X →L[ℝ] X) (hS : FiniteDimensional ℝ S.toLinearMap.range)
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (A : X →L[ℝ] Y) (A' : Y' →L[ℝ] X) :
    FiniteDimensional ℝ ((A.comp (S.comp A')).toLinearMap).range := by
  have hle : ((A.comp (S.comp A')).toLinearMap).range ≤
      (S.toLinearMap.range).map A.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    exact ⟨S (A' y), ⟨A' y, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

theorem weak_image_compact (A : X →L[ℝ] X') (K : Set X)
    (hK : IsCompact (toWeakSpace ℝ X '' K)) :
    IsCompact (toWeakSpace ℝ X' '' (A '' K)) := by
  have h := hK.image (WeakSpace.map A).continuous
  convert h using 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

variable (A : X →L[ℝ] X') (A' : X' →L[ℝ] X)

theorem AP.transfer (hAA' : ∀ y, A (A' y) = y) (h : AP ℝ X) : AP ℝ X' := by
  intro K hK ε hε
  have hpos : 0 < ‖A‖ + 1 := by positivity
  obtain ⟨S, hSfd, hS⟩ := h (A' '' K) (hK.image A'.continuous) (ε / (‖A‖ + 1))
    (div_pos hε hpos)
  refine ⟨A.comp (S.comp A'), fd_range_comp S hSfd A A', fun y hy => ?_⟩
  have h1 := hS (A' y) ⟨y, hy, rfl⟩
  have h2 : (A.comp (S.comp A')) y - y = A (S (A' y) - A' y) := by
    simp [map_sub, hAA']
  rw [h2]
  calc ‖A (S (A' y) - A' y)‖ ≤ ‖A‖ * ‖S (A' y) - A' y‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (ε / (‖A‖ + 1)) := by gcongr
    _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := by
        apply mul_lt_mul_of_pos_right (by linarith) (div_pos hε hpos)
    _ = ε := by field_simp

theorem BAP.transfer (hAA' : ∀ y, A (A' y) = y) (h : BAP ℝ X) : BAP ℝ X' := by
  obtain ⟨B, hB1, hB⟩ := h
  refine ⟨max 1 (‖A‖ * B * ‖A'‖), le_max_left _ _, fun K hK ε hε => ?_⟩
  have hpos : 0 < ‖A‖ + 1 := by positivity
  obtain ⟨S, hSfd, hSn, hS⟩ := hB (A' '' K) (hK.image A'.continuous) (ε / (‖A‖ + 1))
    (div_pos hε hpos)
  refine ⟨A.comp (S.comp A'), fd_range_comp S hSfd A A', ?_, fun y hy => ?_⟩
  · refine le_trans ?_ (le_max_right _ _)
    calc ‖A.comp (S.comp A')‖ ≤ ‖A‖ * ‖S.comp A'‖ := A.opNorm_comp_le _
      _ ≤ ‖A‖ * (‖S‖ * ‖A'‖) := by gcongr; exact S.opNorm_comp_le _
      _ ≤ ‖A‖ * (B * ‖A'‖) := by gcongr
      _ = ‖A‖ * B * ‖A'‖ := by ring
  · have h1 := hS (A' y) ⟨y, hy, rfl⟩
    have h2 : (A.comp (S.comp A')) y - y = A (S (A' y) - A' y) := by
      simp [map_sub, hAA']
    rw [h2]
    calc ‖A (S (A' y) - A' y)‖ ≤ ‖A‖ * ‖S (A' y) - A' y‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (ε / (‖A‖ + 1)) := by gcongr
      _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := by
          apply mul_lt_mul_of_pos_right (by linarith) (div_pos hε hpos)
      _ = ε := by field_simp

theorem WCC.transfer (hAA' : ∀ y, A (A' y) = y) (h : WCC ℝ X) : WCC ℝ X' := by
  intro K hK
  have h1 : IsCompact (A' '' K) := h _ (weak_image_compact A' K hK)
  have h2 := h1.image A.continuous
  convert h2 using 1
  ext y
  constructor
  · intro hy
    exact ⟨A' y, ⟨y, hy, rfl⟩, hAA' y⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    rw [hAA']
    exact hy'

end Transfer

section FiniteDim

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem AP.of_finiteDimensional [FiniteDimensional ℝ X] : AP ℝ X := by
  intro K _ ε hε
  exact ⟨ContinuousLinearMap.id ℝ X, inferInstance, fun x _ => by simpa using hε⟩

theorem WCC.of_finiteDimensional [FiniteDimensional ℝ X] : WCC ℝ X := by
  intro K hK
  haveI : FiniteDimensional ℝ (WeakSpace ℝ X) := Module.Finite.equiv (toWeakSpace ℝ X)
  have hc : Continuous ((toWeakSpace ℝ X).symm : WeakSpace ℝ X →ₗ[ℝ] X) :=
    LinearMap.continuous_of_finiteDimensional _
  have h := hK.image hc
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨toWeakSpace ℝ X x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hy

end FiniteDim

section L1Sum

open Filter Topology

open scoped Pointwise

variable {E : ℕ → Type u} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem l1_hasSum_norm (x : lp E 1) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  have h := lp.hasSum_norm (p := 1) (by simp) x
  simpa using h

/-- Finite sums of the coordinate norms. -/
def psum (N : ℕ) (x : lp E 1) : ℝ := ∑ i ∈ Finset.range N, ‖x i‖

theorem psum_le_norm (N : ℕ) (x : lp E 1) : psum N x ≤ ‖x‖ :=
  sum_le_hasSum _ (fun i _ => norm_nonneg _) (l1_hasSum_norm x)

theorem psum_mono {M N : ℕ} (h : M ≤ N) (x : lp E 1) : psum M x ≤ psum N x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    (fun _ _ _ => norm_nonneg _)

theorem psum_tendsto (x : lp E 1) : Tendsto (fun N => psum N x) atTop (𝓝 ‖x‖) :=
  (l1_hasSum_norm x).tendsto_sum_nat

theorem evalCLM_apply' (i : ℕ) (y : lp E 1) : lp.evalCLM ℝ E 1 i y = y i := rfl

/-- The truncation to the first `N` coordinates. -/
noncomputable def trunc (N : ℕ) (x : lp E 1) : lp E 1 :=
  ∑ i ∈ Finset.range N, lp.single 1 i (x i)

theorem norm_sub_trunc (N : ℕ) (x : lp E 1) : ‖x - trunc N x‖ = ‖x‖ - psum N x := by
  have h := lp.norm_compl_sum_single (p := 1) (by simp) x (Finset.range N)
  simpa [trunc, psum] using h

/-- A functional acting on finitely many coordinates. -/
noncomputable def blockFun (ψ : ∀ i, StrongDual ℝ (E i)) (s : Finset ℕ) :
    StrongDual ℝ (lp E 1) :=
  ∑ i ∈ s, (ψ i).comp (lp.evalCLM ℝ E 1 i)

theorem blockFun_apply (ψ : ∀ i, StrongDual ℝ (E i)) (s : Finset ℕ) (y : lp E 1) :
    blockFun ψ s y = ∑ i ∈ s, ψ i (y i) := by
  simp [blockFun, evalCLM_apply']

theorem abs_blockFun_Ico_le (ψ : ∀ i, StrongDual ℝ (E i)) (hψ : ∀ i, ‖ψ i‖ ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) (y : lp E 1) :
    |blockFun ψ (Finset.Ico m n) y| ≤ psum n y - psum m y := by
  rw [blockFun_apply]
  have h1 : |∑ i ∈ Finset.Ico m n, ψ i (y i)| ≤ ∑ i ∈ Finset.Ico m n, ‖y i‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    calc |ψ i (y i)| = ‖ψ i (y i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ψ i‖ * ‖y i‖ := (ψ i).le_opNorm _
      _ ≤ 1 * ‖y i‖ := by gcongr; exact hψ i
      _ = ‖y i‖ := one_mul _
  have h2 : ∑ i ∈ Finset.Ico m n, ‖y i‖ = psum n y - psum m y :=
    Finset.sum_Ico_eq_sub _ hmn
  linarith

section Series

variable (g : ℕ → StrongDual ℝ (lp E 1)) (N : ℕ → ℕ)

theorem series_partial_le (hN : Monotone N)
    (hdom : ∀ t y, |g t y| ≤ psum (N (t + 1)) y - psum (N t) y) (y : lp E 1) (T0 T : ℕ) :
    ∑ s ∈ Finset.range T, |g (s + T0) y| ≤ ‖y‖ - psum (N T0) y := by
  have key : ∑ s ∈ Finset.range T, |g (s + T0) y| ≤ psum (N (T + T0)) y - psum (N T0) y := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have h := hdom (T + T0) y
      have e : T + 1 + T0 = T + T0 + 1 := by ring
      rw [e]
      linarith
  linarith [psum_le_norm (N (T + T0)) y]

theorem series_summable (hN : Monotone N)
    (hdom : ∀ t y, |g t y| ≤ psum (N (t + 1)) y - psum (N t) y) (y : lp E 1) (T0 : ℕ) :
    Summable (fun s => g (s + T0) y) := by
  have h : Summable (fun s => |g (s + T0) y|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _)
      (fun T => series_partial_le g N hN hdom y T0 T)
  exact Summable.of_abs h

theorem series_tail_le (hN : Monotone N)
    (hdom : ∀ t y, |g t y| ≤ psum (N (t + 1)) y - psum (N t) y) (y : lp E 1) (T0 : ℕ) :
    |∑' s, g (s + T0) y| ≤ ‖y‖ - psum (N T0) y := by
  have h : Summable (fun s => |g (s + T0) y|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _)
      (fun T => series_partial_le g N hN hdom y T0 T)
  have h1 : |∑' s, g (s + T0) y| ≤ ∑' s, |g (s + T0) y| := by
    have := norm_tsum_le_tsum_norm (f := fun s => g (s + T0) y) (by simpa using h)
    simpa using this
  exact h1.trans (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _)
    (fun T => series_partial_le g N hN hdom y T0 T))

/-- The sum of a dominated series of functionals, as a continuous functional. -/
noncomputable def seriesFun (hN : Monotone N)
    (hdom : ∀ t y, |g t y| ≤ psum (N (t + 1)) y - psum (N t) y) : StrongDual ℝ (lp E 1) :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' t, g t y
      map_add' := fun y y' => by
        have h1 := series_summable g N hN hdom y 0
        have h2 := series_summable g N hN hdom y' 0
        simp only [add_zero] at h1 h2
        simp only [map_add]
        exact h1.tsum_add h2
      map_smul' := fun c y => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
    1 (fun y => by
      have h := series_tail_le g N hN hdom y 0
      simp only [add_zero] at h
      have h2 := psum_le_norm (N 0) y
      have h3 : 0 ≤ psum (N 0) y := Finset.sum_nonneg fun _ _ => norm_nonneg _
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
      linarith)

theorem seriesFun_apply (hN : Monotone N)
    (hdom : ∀ t y, |g t y| ≤ psum (N (t + 1)) y - psum (N t) y) (y : lp E 1) :
    seriesFun g N hN hdom y = ∑' t, g t y := rfl

theorem seriesFun_split (hN : Monotone N)
    (hdom : ∀ t y, |g t y| ≤ psum (N (t + 1)) y - psum (N t) y) (y : lp E 1) (T : ℕ) :
    seriesFun g N hN hdom y = ∑ s ∈ Finset.range T, g s y + ∑' s, g (s + T) y := by
  rw [seriesFun_apply]
  have h := series_summable g N hN hdom y 0
  simp only [add_zero] at h
  exact (h.sum_add_tsum_nat_add T).symm

end Series

/-- Signs chosen recursively so that the head never cancels the diagonal term. -/
noncomputable def signSeq (t0 : ℕ) (a : ℕ → ℕ → ℝ) : ℕ → ℝ
  | t => if t < t0 then 0 else
      if 0 ≤ ∑ s : Fin t, signSeq t0 a s.1 * a s.1 t then 1 else -1
termination_by t => t
decreasing_by exact s.2

theorem signSeq_eq (t0 : ℕ) (a : ℕ → ℕ → ℝ) (t : ℕ) :
    signSeq t0 a t = if t < t0 then 0 else
      if 0 ≤ ∑ s ∈ Finset.range t, signSeq t0 a s * a s t then 1 else -1 := by
  rw [signSeq, Fin.sum_univ_eq_sum_range (fun s => signSeq t0 a s * a s t) t]

theorem abs_signSeq_le (t0 : ℕ) (a : ℕ → ℕ → ℝ) (t : ℕ) : |signSeq t0 a t| ≤ 1 := by
  rw [signSeq_eq]
  split_ifs <;> simp

theorem signSeq_of_lt (t0 : ℕ) (a : ℕ → ℕ → ℝ) {t : ℕ} (h : t < t0) : signSeq t0 a t = 0 := by
  rw [signSeq_eq, if_pos h]

theorem signSeq_key (t0 : ℕ) (a : ℕ → ℕ → ℝ) {t : ℕ} (h : t0 ≤ t) {b : ℝ} (hb : 0 ≤ b) :
    b ≤ |∑ s ∈ Finset.range t, signSeq t0 a s * a s t + signSeq t0 a t * b| := by
  have hdef := signSeq_eq t0 a t
  rw [if_neg (not_lt.2 h)] at hdef
  by_cases hA : 0 ≤ ∑ s ∈ Finset.range t, signSeq t0 a s * a s t
  · rw [if_pos hA] at hdef
    rw [hdef, one_mul]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [if_neg hA] at hdef
    rw [hdef]
    refine le_trans ?_ (neg_le_abs _)
    push_neg at hA
    linarith

/-- Weakly compact subsets of an `ℓ¹`-sum have uniformly small tails. -/
theorem tails_of_weakCompact (K : Set (lp E 1))
    (hK : IsCompact (toWeakSpace ℝ (lp E 1) '' K)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ∀ x ∈ K, ‖x‖ - psum N x ≤ δ := by
  by_contra hcon
  have hcon' : ∀ N, ∃ x, x ∈ K ∧ δ < ‖x‖ - psum N x := by
    intro N
    by_contra h
    exact hcon ⟨N, fun x hx => not_lt.1 fun hlt => h ⟨x, hx, hlt⟩⟩
  choose pick hpickK hpick using hcon'
  have hη : 0 < δ / 8 := by positivity
  have hcut : ∀ (x : lp E 1) (N : ℕ), ∃ N', N < N' ∧ ‖x‖ - psum N' x < δ / 8 := by
    intro x N
    have h1 : ∀ᶠ N' in atTop, ‖x‖ - δ / 8 < psum N' x :=
      (psum_tendsto x).eventually (lt_mem_nhds (by linarith))
    obtain ⟨N', hN', hN'2⟩ := (h1.and (eventually_gt_atTop N)).exists
    exact ⟨N', hN'2, by linarith⟩
  choose cut hcutgt hcutlt using hcut
  let Nseq : ℕ → ℕ := fun t => Nat.rec 0 (fun _ n => cut (pick n) n) t
  have hNs : ∀ t, Nseq (t + 1) = cut (pick (Nseq t)) (Nseq t) := fun t => rfl
  let xs : ℕ → lp E 1 := fun t => pick (Nseq t)
  have hNlt : ∀ t, Nseq t < Nseq (t + 1) := fun t => by rw [hNs]; exact hcutgt _ _
  have hNmono : Monotone Nseq := monotone_nat_of_le_succ fun t => (hNlt t).le
  have hNstrict : StrictMono Nseq := strictMono_nat_of_lt_succ hNlt
  have hx1 : ∀ t, δ < ‖xs t‖ - psum (Nseq t) (xs t) := fun t => hpick _
  have hx2 : ∀ t, ‖xs t‖ - psum (Nseq (t + 1)) (xs t) < δ / 8 := fun t => by
    rw [hNs]; exact hcutlt _ _
  have hψ : ∀ t i, ∃ g : StrongDual ℝ (E i), ‖g‖ ≤ 1 ∧ g (xs t i) = ‖xs t i‖ :=
    fun t i => exists_dual_vector'' ℝ (xs t i)
  choose ψ hψ1 hψ2 using hψ
  let φ : ℕ → StrongDual ℝ (lp E 1) :=
    fun t => blockFun (ψ t) (Finset.Ico (Nseq t) (Nseq (t + 1)))
  have hφdom : ∀ t y, |φ t y| ≤ psum (Nseq (t + 1)) y - psum (Nseq t) y :=
    fun t y => abs_blockFun_Ico_le (ψ t) (hψ1 t) (hNlt t).le y
  have hφself : ∀ t, φ t (xs t) = psum (Nseq (t + 1)) (xs t) - psum (Nseq t) (xs t) := by
    intro t
    change blockFun (ψ t) (Finset.Ico (Nseq t) (Nseq (t + 1))) (xs t) = _
    rw [blockFun_apply]
    have h2 : ∑ i ∈ Finset.Ico (Nseq t) (Nseq (t + 1)), ‖xs t i‖
        = psum (Nseq (t + 1)) (xs t) - psum (Nseq t) (xs t) :=
      Finset.sum_Ico_eq_sub _ (hNlt t).le
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => hψ2 t i
  -- a weak cluster point of the sequence
  obtain ⟨z, hzK, hz⟩ := hK.exists_mapClusterPt_of_frequently (l := atTop)
    (f := fun t => toWeakSpace ℝ (lp E 1) (xs t))
    (Frequently.of_forall fun t => ⟨xs t, hpickK _, rfl⟩)
  obtain ⟨xstar, -, rfl⟩ := hzK
  obtain ⟨t0, ht0⟩ : ∃ t0, ‖xstar‖ - psum (Nseq t0) xstar < δ / 8 := by
    have h1 : Tendsto (fun t => psum (Nseq t) xstar) atTop (𝓝 ‖xstar‖) :=
      (psum_tendsto xstar).comp hNstrict.tendsto_atTop
    have h2 : ∀ᶠ t in atTop, ‖xstar‖ - δ / 8 < psum (Nseq t) xstar :=
      h1.eventually (lt_mem_nhds (by linarith))
    obtain ⟨t0, ht0⟩ := h2.exists
    exact ⟨t0, by linarith⟩
  let a : ℕ → ℕ → ℝ := fun s t => φ s (xs t)
  let g : ℕ → StrongDual ℝ (lp E 1) := fun t => signSeq t0 a t • φ t
  have hgdom : ∀ t y, |g t y| ≤ psum (Nseq (t + 1)) y - psum (Nseq t) y := by
    intro t y
    change |signSeq t0 a t * φ t y| ≤ _
    rw [abs_mul]
    calc |signSeq t0 a t| * |φ t y| ≤ 1 * |φ t y| := by
          gcongr; exact abs_signSeq_le t0 a t
      _ = |φ t y| := one_mul _
      _ ≤ _ := hφdom t y
  let F : StrongDual ℝ (lp E 1) := seriesFun g Nseq hNmono hgdom
  -- the value at the cluster point is small
  have hFstar : |F xstar| ≤ δ / 8 := by
    have hsplit := seriesFun_split g Nseq hNmono hgdom xstar t0
    have hzero : ∑ s ∈ Finset.range t0, g s xstar = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      change signSeq t0 a s * φ s xstar = 0
      rw [signSeq_of_lt t0 a (Finset.mem_range.1 hs), zero_mul]
    have htail := series_tail_le g Nseq hNmono hgdom xstar t0
    change |seriesFun g Nseq hNmono hgdom xstar| ≤ δ / 8
    rw [hsplit, hzero, zero_add]
    linarith
  -- the values along the sequence are large
  have hFseq : ∀ t, t0 ≤ t → 3 * δ / 4 ≤ |F (xs t)| := by
    intro t ht
    have hsplit := seriesFun_split g Nseq hNmono hgdom (xs t) (t + 1)
    have htail := series_tail_le g Nseq hNmono hgdom (xs t) (t + 1)
    have hb : 0 ≤ φ t (xs t) := by
      rw [hφself]
      linarith [psum_mono (hNlt t).le (xs t)]
    have hkey := signSeq_key t0 a ht hb
    have hhead : ∑ s ∈ Finset.range (t + 1), g s (xs t)
        = ∑ s ∈ Finset.range t, signSeq t0 a s * a s t + signSeq t0 a t * φ t (xs t) := by
      rw [Finset.sum_range_succ]
      rfl
    have hbig : δ - δ / 8 ≤ φ t (xs t) := by
      rw [hφself]
      linarith [hx1 t, hx2 t]
    change 3 * δ / 4 ≤ |seriesFun g Nseq hNmono hgdom (xs t)|
    rw [hsplit, hhead]
    have habs := abs_sub_abs_le_abs_add
      (∑ s ∈ Finset.range t, signSeq t0 a s * a s t + signSeq t0 a t * φ t (xs t))
      (∑' s, g (s + (t + 1)) (xs t))
    linarith [hx2 t]
  -- weak continuity of `F` gives a contradiction
  have hcont : Continuous (fun y : WeakSpace ℝ (lp E 1) => F y) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (lp E 1)).flip F
  have hopen : ∀ᶠ y : WeakSpace ℝ (lp E 1) in 𝓝 (toWeakSpace ℝ (lp E 1) xstar),
      |F y - F xstar| < δ / 8 := by
    have h1 : Tendsto (fun y : WeakSpace ℝ (lp E 1) => F y)
        (𝓝 (toWeakSpace ℝ (lp E 1) xstar)) (𝓝 (F xstar)) := hcont.tendsto _
    have h2 := (Metric.tendsto_nhds.1 h1) (δ / 8) hη
    simpa [Real.dist_eq] using h2
  obtain ⟨t, ht1, ht2⟩ := ((hz.frequently hopen).and_eventually (eventually_ge_atTop t0)).exists
  have h3 := hFseq t ht2
  have h4 : |F (xs t)| ≤ |F (xs t) - F xstar| + |F xstar| := by
    have := abs_add_le (F (xs t) - F xstar) (F xstar)
    simpa using this
  have h5 : |F (xs t) - F xstar| < δ / 8 := ht1
  linarith

theorem coord_weak_compact (K : Set (lp E 1))
    (hK : IsCompact (toWeakSpace ℝ (lp E 1) '' K)) (i : ℕ) :
    IsCompact (toWeakSpace ℝ (E i) '' ((fun x : lp E 1 => x i) '' K)) :=
  weak_image_compact (lp.evalCLM ℝ E 1 i) K hK

/-- An `ℓ¹`-sum of spaces in which weakly compact sets are compact has the same property. -/
theorem WCC.l1sum [∀ i, CompleteSpace (E i)] (h : ∀ i, WCC ℝ (E i)) : WCC ℝ (lp E 1) := by
  intro K hK
  have hclosed : IsClosed K := by
    have h1 : IsClosed (toWeakSpace ℝ (lp E 1) '' K) := hK.isClosed
    have h2 : K = (toWeakSpaceCLM ℝ (lp E 1)) ⁻¹' (toWeakSpace ℝ (lp E 1) '' K) := by
      ext x
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have hyx : y = x := (toWeakSpace ℝ (lp E 1)).injective hxy
        rwa [← hyx]
    rw [h2]
    exact h1.preimage (toWeakSpaceCLM ℝ (lp E 1)).continuous
  have hcoord : ∀ i, IsCompact ((fun x : lp E 1 => x i) '' K) :=
    fun i => h i _ (coord_weak_compact K hK i)
  refine TotallyBounded.isCompact_of_isClosed ?_ hclosed
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := tails_of_weakCompact K hK (ε / 2) (by positivity)
  have hQ : ∀ n, ∃ Q : Set (lp E 1), IsCompact Q ∧ ∀ x ∈ K, trunc n x ∈ Q := by
    intro n
    induction n with
    | zero => exact ⟨{0}, isCompact_singleton, fun x _ => by simp [trunc]⟩
    | succ n ih =>
      obtain ⟨Q, hQc, hQ⟩ := ih
      refine ⟨Q + (lp.singleContinuousLinearMap ℝ E 1 n) '' ((fun x : lp E 1 => x n) '' K),
        hQc.add ((hcoord n).image (lp.singleContinuousLinearMap ℝ E 1 n).continuous),
        fun x hx => ?_⟩
      rw [trunc, Finset.sum_range_succ]
      exact Set.add_mem_add (hQ x hx) ⟨x n, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨Q, hQc, hQ⟩ := hQ N
  obtain ⟨t, htfin, hQt⟩ := (Metric.totallyBounded_iff.1 hQc.totallyBounded) (ε / 2)
    (by positivity)
  refine ⟨t, htfin, fun x hx => ?_⟩
  obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hQt (hQ x hx))
  refine Set.mem_iUnion₂.2 ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  have h1 : dist x (trunc N x) ≤ ε / 2 := by
    rw [dist_eq_norm, norm_sub_trunc]
    exact hN x hx
  calc dist x y ≤ dist x (trunc N x) + dist (trunc N x) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- An `ℓ¹`-sum of spaces with the approximation property has it. -/
theorem AP.l1sum (h : ∀ i, AP ℝ (E i)) : AP ℝ (lp E 1) := by
  intro K hK ε hε
  have hKw : IsCompact (toWeakSpace ℝ (lp E 1) '' K) :=
    hK.image (toWeakSpaceCLM ℝ (lp E 1)).continuous
  obtain ⟨N, hN⟩ := tails_of_weakCompact K hKw (ε / 2) (by positivity)
  have hcoord : ∀ i, IsCompact ((fun x : lp E 1 => x i) '' K) :=
    fun i => hK.image (lp.evalCLM ℝ E 1 i).continuous
  have hR : ∀ i, ∃ R : E i →L[ℝ] E i, FiniteDimensional ℝ R.toLinearMap.range ∧
      ∀ y ∈ (fun x : lp E 1 => x i) '' K, ‖R y - y‖ < ε / (2 * (N + 1)) :=
    fun i => h i _ (hcoord i) _ (by positivity)
  choose R hRfd hR using hR
  let P : ℕ → (lp E 1 →L[ℝ] lp E 1) := fun i =>
    (lp.singleContinuousLinearMap ℝ E 1 i).comp ((R i).comp (lp.evalCLM ℝ E 1 i))
  let S : ℕ → (lp E 1 →L[ℝ] lp E 1) := fun n => ∑ i ∈ Finset.range n, P i
  have hSfd : ∀ n, FiniteDimensional ℝ (S n).toLinearMap.range := by
    intro n
    induction n with
    | zero =>
      have h0 : (S 0).toLinearMap.range = ⊥ := by
        simp [S]
      rw [h0]
      infer_instance
    | succ n ih =>
      have hle : (S (n + 1)).toLinearMap.range ≤
          (S n).toLinearMap.range ⊔ (P n).toLinearMap.range := by
        have hs : S (n + 1) = S n + P n := Finset.sum_range_succ _ _
        rw [hs]
        exact LinearMap.range_add_le _ _
      have h1 := ih
      have h2 : FiniteDimensional ℝ (P n).toLinearMap.range :=
        fd_range_comp (R n) (hRfd n) _ _
      exact Submodule.finiteDimensional_of_le hle
  refine ⟨S N, hSfd N, fun x hx => ?_⟩
  have h1 : S N x - trunc N x = ∑ i ∈ Finset.range N, lp.single 1 i (R i (x i) - x i) := by
    simp only [S, P, trunc, sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [evalCLM_apply', lp.single_sub]
  have h2 : ‖S N x - trunc N x‖ ≤ ∑ _i ∈ Finset.range N, ε / (2 * (N + 1)) := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [lp.norm_single (by norm_num)]
    exact (hR i (x i) ⟨x, hx, rfl⟩).le
  have h3 : ‖trunc N x - x‖ ≤ ε / 2 := by
    rw [norm_sub_rev, norm_sub_trunc]
    exact hN x hx
  have h4 : ∑ _i ∈ Finset.range N, ε / (2 * (N + 1)) < ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have e : (N : ℝ) * (ε / (2 * (N + 1))) = (ε / 2) * (N / (N + 1)) := by
      field_simp
    rw [e]
    have hlt : (N : ℝ) / (N + 1) < 1 := by
      rw [div_lt_one hN1]
      linarith
    nlinarith
  calc ‖S N x - x‖ = ‖(S N x - trunc N x) + (trunc N x - x)‖ := by
        congr 1
        abel
    _ ≤ ‖S N x - trunc N x‖ + ‖trunc N x - x‖ := norm_add_le _ _
    _ < ε := by linarith

end L1Sum

end P356663

namespace P356663

open MO212566 Filter Topology

open scoped ZeroAtInfty

instance instCompleteC0 : CompleteSpace C0Space :=
  inferInstanceAs (CompleteSpace C₀(ℕ, ℝ))

instance instCompleteXSpace : CompleteSpace XSpace :=
  @Submodule.Quotient.completeSpace C0Space _ ℝ _ _ MSub _

/-- The finitely many vectors of level at most `k` used by the trace argument. -/
noncomputable def spanSet (k : ℕ) : Finset XSpace := by
  classical
  exact (Finset.range (k + 1)).biUnion fun n => (wordsOfLen n).image xVec ∪ FSet n

/-- The finite-dimensional pieces. -/
noncomputable def Ek (k : ℕ) : Submodule ℝ XSpace := Submodule.span ℝ (spanSet k : Set XSpace)

instance instFDEk (k : ℕ) : FiniteDimensional ℝ (Ek k) :=
  FiniteDimensional.span_finset ℝ (spanSet k)

instance instCompleteEk (k : ℕ) : CompleteSpace (Ek k) := FiniteDimensional.complete ℝ (Ek k)

theorem xVec_mem_Ek {n k : ℕ} (h : n ≤ k) {u : Word} (hu : u ∈ wordsOfLen n) :
    xVec u ∈ Ek k := by
  classical
  refine Submodule.subset_span ?_
  simp only [spanSet, Finset.coe_biUnion, Finset.coe_range, Set.mem_Iio, Set.mem_iUnion,
    Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
  exact ⟨n, Nat.lt_succ_of_le h, Or.inl ⟨u, hu, rfl⟩⟩

theorem FSet_mem_Ek {n k : ℕ} (h : n ≤ k) {y : XSpace} (hy : y ∈ FSet n) : y ∈ Ek k := by
  classical
  refine Submodule.subset_span ?_
  simp only [spanSet, Finset.coe_biUnion, Finset.coe_range, Set.mem_Iio, Set.mem_iUnion,
    Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
  exact ⟨n, Nat.lt_succ_of_le h, Or.inr hy⟩

/-- The `ℓ¹`-sum of the finite-dimensional pieces. -/
abbrev ZSp : Type := lp (fun k : ℕ => ↥(Ek k)) 1

theorem summable_coe (x : ZSp) : Summable (fun k => ((x k : Ek k) : XSpace)) := by
  apply Summable.of_norm
  have h := (l1_hasSum_norm x).summable
  simpa using h

/-- The sum map onto the quotient of `c₀`. -/
noncomputable def qSum : ZSp →L[ℝ] XSpace :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' k, ((x k : Ek k) : XSpace)
      map_add' := fun x y => by
        have h := (summable_coe x).tsum_add (summable_coe y)
        rw [← h]
        rfl
      map_smul' := fun c x => by
        have h := (summable_coe x).tsum_const_smul c
        rw [RingHom.id_apply, ← h]
        rfl }
    1 (fun x => by
      have h1 : Summable (fun k => ‖((x k : Ek k) : XSpace)‖) := by
        have h := (l1_hasSum_norm x).summable
        simpa using h
      have h2 := norm_tsum_le_tsum_norm h1
      have h3 : ∑' k, ‖((x k : Ek k) : XSpace)‖ = ‖x‖ := by
        have h := (l1_hasSum_norm x).tsum_eq
        simpa using h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      linarith)

theorem qSum_apply (x : ZSp) : qSum x = ∑' k, ((x k : Ek k) : XSpace) := rfl

theorem norm_qSum_le (x : ZSp) : ‖qSum x‖ ≤ ‖x‖ := by
  have h := qSum.le_opNorm x
  have h1 : ‖qSum‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖qSum x‖ ≤ ‖qSum‖ * ‖x‖ := h
    _ ≤ 1 * ‖x‖ := by gcongr
    _ = ‖x‖ := one_mul _

theorem qSum_single (k : ℕ) (y : Ek k) :
    qSum (lp.single 1 k y) = (y : XSpace) := by
  rw [qSum_apply, tsum_eq_single k]
  · rw [lp.single_apply_self]
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj]
    rfl

/-- A continuous projection onto the finite-dimensional piece. -/
noncomputable def projE (k : ℕ) : XSpace →L[ℝ] Ek k :=
  Classical.choose (Submodule.ClosedComplemented.of_finiteDimensional (Ek k))

theorem projE_apply (k : ℕ) (y : Ek k) : projE k (y : XSpace) = y :=
  Classical.choose_spec (Submodule.ClosedComplemented.of_finiteDimensional (Ek k)) y

/-- The lift of the `k`-th piece into the sum. -/
noncomputable def lift (k : ℕ) : XSpace →L[ℝ] ZSp :=
  (lp.singleContinuousLinearMap ℝ (fun k : ℕ => ↥(Ek k)) 1 k).comp (projE k)

theorem lift_of_mem (k : ℕ) {y : XSpace} (hy : y ∈ Ek k) :
    lift k y = lp.single 1 k (⟨y, hy⟩ : Ek k) := by
  have h := projE_apply k ⟨y, hy⟩
  simp only [lift, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  rw [show projE k y = (⟨y, hy⟩ : Ek k) from h]

theorem qSum_lift (k : ℕ) {y : XSpace} (hy : y ∈ Ek k) : qSum (lift k y) = y := by
  rw [lift_of_mem k hy, qSum_single]

theorem norm_lift (k : ℕ) {y : XSpace} (hy : y ∈ Ek k) : ‖lift k y‖ = ‖y‖ := by
  rw [lift_of_mem k hy, lp.norm_single (by norm_num)]
  rfl

/-- The graph of `c • qSum`, cut out as a kernel. -/
noncomputable def graphCond (c : ℝ) : (ZSp × XSpace) →L[ℝ] XSpace :=
  ContinuousLinearMap.snd ℝ ZSp XSpace - c • qSum.comp (ContinuousLinearMap.fst ℝ ZSp XSpace)

/-- The renormed copy of the sum: the graph of `c • qSum` with the maximum norm. -/
noncomputable def Gsp (c : ℝ) : Submodule ℝ (ZSp × XSpace) :=
  LinearMap.ker (graphCond c).toLinearMap

theorem mem_Gsp (c : ℝ) (p : ZSp × XSpace) : p ∈ Gsp c ↔ p.2 = c • qSum p.1 := by
  simp [Gsp, graphCond, sub_eq_zero]

instance instCompleteGsp (c : ℝ) : CompleteSpace (Gsp c) :=
  IsComplete.completeSpace_coe (ContinuousLinearMap.isClosed_ker (graphCond c)).isComplete

/-- The graph map. -/
noncomputable def gam (c : ℝ) : ZSp →L[ℝ] Gsp c :=
  ContinuousLinearMap.codRestrict
    ((ContinuousLinearMap.id ℝ ZSp).prod (c • qSum)) (Gsp c)
    (fun x => by rw [mem_Gsp]; rfl)

theorem gam_coe (c : ℝ) (x : ZSp) : ((gam c x : Gsp c) : ZSp × XSpace) = (x, c • qSum x) := rfl

/-- The first coordinate, inverse to the graph map. -/
noncomputable def fstG (c : ℝ) : Gsp c →L[ℝ] ZSp :=
  (ContinuousLinearMap.fst ℝ ZSp XSpace).comp (Gsp c).subtypeL

/-- The second coordinate. -/
noncomputable def sndG (c : ℝ) : Gsp c →L[ℝ] XSpace :=
  (ContinuousLinearMap.snd ℝ ZSp XSpace).comp (Gsp c).subtypeL

theorem fstG_gam (c : ℝ) (x : ZSp) : fstG c (gam c x) = x := rfl

theorem gam_fstG (c : ℝ) (b : Gsp c) : gam c (fstG c b) = b := by
  apply Subtype.ext
  have hb := (mem_Gsp c b.1).1 b.2
  rw [gam_coe]
  exact Prod.ext rfl hb.symm

theorem sndG_gam (c : ℝ) (x : ZSp) : sndG c (gam c x) = c • qSum x := rfl

theorem norm_sndG_le (c : ℝ) (b : Gsp c) : ‖sndG c b‖ ≤ ‖b‖ := by
  change ‖(b : ZSp × XSpace).2‖ ≤ ‖(b : ZSp × XSpace)‖
  exact norm_snd_le _

theorem norm_gam (c : ℝ) (x : ZSp) : ‖gam c x‖ = max ‖x‖ ‖c • qSum x‖ := by
  change ‖((gam c x : Gsp c) : ZSp × XSpace)‖ = _
  rw [gam_coe, Prod.norm_def]

end P356663

namespace P356663

open MO212566 Filter Topology

theorem zQ_uniform_small {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Lop : V →L[ℝ] XSpace) (hL : FiniteDimensional ℝ Lop.toLinearMap.range)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ wordsOfLen n, ∀ v : V, ‖v‖ ≤ 1 → |zQ u (Lop v)| ≤ ε := by
  classical
  let R : Submodule ℝ XSpace := Lop.toLinearMap.range
  have _ : FiniteDimensional ℝ R := hL
  let _ : ProperSpace R := FiniteDimensional.proper ℝ R
  let KT : Set XSpace := (R.subtype : R → XSpace) '' Metric.closedBall (0 : R) ‖Lop‖
  have hKT_compact : IsCompact KT :=
    (isCompact_closedBall (0 : R) ‖Lop‖).image continuous_subtype_val
  have hKT_mem : ∀ v : V, ‖v‖ ≤ 1 → Lop v ∈ KT := by
    intro v hv
    refine ⟨⟨Lop v, ⟨v, rfl⟩⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Lop v‖ ≤ ‖Lop‖
    calc
      ‖Lop v‖ ≤ ‖Lop‖ * ‖v‖ := Lop.le_opNorm v
      _ ≤ ‖Lop‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg Lop)
      _ = ‖Lop‖ := mul_one _
  obtain ⟨F, hF_cover⟩ := hKT_compact.elim_finite_subcover
    (fun y : XSpace => Metric.ball y (ε / 13))
    (fun _ => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by linarith)⟩)
  have hNy : ∀ y : XSpace, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ wordsOfLen n, |zQ u y| < ε / 2 :=
    fun y => zQ_tendsto_zero_of_point y (by linarith)
  choose Nf hNf using hNy
  refine ⟨F.sup Nf, fun n hn u hu v hv => ?_⟩
  have hmem : Lop v ∈ ⋃ y ∈ F, Metric.ball y (ε / 13) := hF_cover (hKT_mem v hv)
  rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyF, hyball⟩
  have hdist : ‖Lop v - y‖ < ε / 13 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hyball
  have h1 : |zQ u (Lop v - y)| ≤ 6 * (ε / 13) := by
    calc
      |zQ u (Lop v - y)| ≤ ‖zQ u‖ * ‖Lop v - y‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (zQ u) (Lop v - y)
      _ ≤ 6 * (ε / 13) := mul_le_mul (norm_zQ_le u) hdist.le (norm_nonneg _) (by norm_num)
  have h2 : |zQ u y| < ε / 2 := hNf y n ((Finset.le_sup hyF).trans hn) u hu
  have hsplit : zQ u (Lop v) = zQ u (Lop v - y) + zQ u y := by
    rw [map_sub]; ring
  rw [hsplit]
  linarith [abs_add_le (zQ u (Lop v - y)) (zQ u y)]

theorem sScale_anti {m n : ℕ} (h : m ≤ n) : sScale n ≤ sScale m := by
  unfold sScale
  exact pow_le_pow_of_le_one rConst_pos.le rConst_lt_one.le (Nat.div_le_div_right h)

theorem beta_ge_of_close (n : ℕ) (S : XSpace →L[ℝ] XSpace) {θ : ℝ}
    (h : ∀ u ∈ wordsOfLen n, ‖S (xVec u) - xVec u‖ ≤ θ) : 1 - 6 * θ ≤ beta n S := by
  unfold beta
  have hterm : ∀ u ∈ wordsOfLen n, 1 - 6 * θ ≤ zQ u (S (xVec u)) := by
    intro u hu
    have h1 : zQ u (S (xVec u)) = 1 + zQ u (S (xVec u) - xVec u) := by
      rw [map_sub, zQ_xVec, if_pos rfl]; ring
    have h2 : |zQ u (S (xVec u) - xVec u)| ≤ 6 * θ := by
      calc |zQ u (S (xVec u) - xVec u)| = ‖zQ u (S (xVec u) - xVec u)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖zQ u‖ * ‖S (xVec u) - xVec u‖ := (zQ u).le_opNorm _
        _ ≤ 6 * θ := mul_le_mul (norm_zQ_le u) (h u hu) (norm_nonneg _) (by norm_num)
    rw [h1]
    linarith [neg_abs_le (zQ u (S (xVec u) - xVec u))]
  have hsum : (2 : ℝ) ^ n * (1 - 6 * θ) ≤ ∑ u ∈ wordsOfLen n, zQ u (S (xVec u)) := by
    calc (2 : ℝ) ^ n * (1 - 6 * θ) = ∑ _u ∈ wordsOfLen n, (1 - 6 * θ) := by
          rw [Finset.sum_const, card_wordsOfLen, nsmul_eq_mul]
          push_cast
          rfl
      _ ≤ _ := Finset.sum_le_sum hterm
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  calc 1 - 6 * θ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (1 - 6 * θ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpow.le)

theorem abs_beta_le_of_small (n : ℕ) (S : XSpace →L[ℝ] XSpace) {θ : ℝ}
    (h : ∀ u ∈ wordsOfLen n, |zQ u (S (xVec u))| ≤ θ) : |beta n S| ≤ θ := by
  unfold beta
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.2 hpow)]
  have hsum : |∑ u ∈ wordsOfLen n, zQ u (S (xVec u))| ≤ (2 : ℝ) ^ n * θ := by
    calc |∑ u ∈ wordsOfLen n, zQ u (S (xVec u))|
        ≤ ∑ u ∈ wordsOfLen n, |zQ u (S (xVec u))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ wordsOfLen n, θ := Finset.sum_le_sum h
      _ = (2 : ℝ) ^ n * θ := by
          rw [Finset.sum_const, card_wordsOfLen, nsmul_eq_mul]
          push_cast
          rfl
  calc ((2 : ℝ) ^ n)⁻¹ * |∑ u ∈ wordsOfLen n, zQ u (S (xVec u))|
      ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * θ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpow.le)
    _ = θ := by field_simp

theorem abs_beta_sub_le_tele (L k : ℕ) (hLk : L ≤ k) (S : XSpace →L[ℝ] XSpace) {lam : ℝ}
    (hlam : 0 ≤ lam) (hS : ∀ n, L ≤ n → n < k → ∀ y ∈ FSet n, ‖S y‖ ≤ lam) :
    |beta L S - beta k S| ≤ 10 * Real.sqrt 2 * lam * sScale L * (8 / (1 - rConst)) := by
  have hCnn : 0 ≤ 10 * Real.sqrt 2 * lam * sScale L := by
    have := sScale_pos L
    positivity
  have hstep : ∀ n, L ≤ n → n < k →
      |beta n S - beta (n + 1) S| ≤ 10 * Real.sqrt 2 * lam * sScale L * sScale n := by
    intro n hLn hnk
    have hsn := sScale_pos n
    have h := abs_beta_sub_succ_le n S (M := sScale n * lam) (by positivity) (fun y hy => by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hsn]
      exact mul_le_mul_of_nonneg_left (hS n hLn hnk y hy) hsn.le)
    have h2 : sScale n ≤ sScale L := sScale_anti hLn
    have h3 : sScale n * sScale n ≤ sScale L * sScale n :=
      mul_le_mul_of_nonneg_right h2 hsn.le
    calc |beta n S - beta (n + 1) S| ≤ 10 * Real.sqrt 2 * sScale n * (sScale n * lam) := h
      _ = (10 * Real.sqrt 2 * lam) * (sScale n * sScale n) := by ring
      _ ≤ (10 * Real.sqrt 2 * lam) * (sScale L * sScale n) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 10 * Real.sqrt 2 * lam * sScale L * sScale n := by ring
  have hind : ∀ j, L + j ≤ k → |beta L S - beta (L + j) S| ≤
      10 * Real.sqrt 2 * lam * sScale L * ∑ n ∈ Finset.range (L + j), sScale n := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [add_zero, sub_self, abs_zero]
      exact mul_nonneg hCnn (Finset.sum_nonneg fun n _ => (sScale_pos n).le)
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep (L + j) (by omega) (by omega)
      have e : L + (j + 1) = L + j + 1 := by ring
      rw [e, Finset.sum_range_succ, mul_add]
      have h3 : |beta L S - beta (L + j + 1) S| ≤
          |beta L S - beta (L + j) S| + |beta (L + j) S - beta (L + j + 1) S| := by
        have := abs_add_le (beta L S - beta (L + j) S) (beta (L + j) S - beta (L + j + 1) S)
        simpa using this
      linarith
  have hfin := hind (k - L) (by omega)
  have e : L + (k - L) = k := by omega
  rw [e] at hfin
  calc |beta L S - beta k S|
      ≤ 10 * Real.sqrt 2 * lam * sScale L * ∑ n ∈ Finset.range k, sScale n := hfin
    _ ≤ 10 * Real.sqrt 2 * lam * sScale L * (8 / (1 - rConst)) :=
        mul_le_mul_of_nonneg_left (sum_sScale_le k) hCnn

/-- The renormed sums have large bounded-approximation constants. -/
theorem core_noBAP (lam : ℝ) (hlam : 0 ≤ lam) (c : ℝ) (hc : 12 * (1 + 2 * lam) ≤ c) :
    ∃ Fs : Finset (Gsp c), ¬ ∃ T : Gsp c →L[ℝ] Gsp c,
      FiniteDimensional ℝ T.toLinearMap.range ∧ ‖T‖ ≤ lam ∧ ∀ b ∈ Fs, ‖T b - b‖ < 1 := by
  classical
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hr : 0 < 1 - rConst := sub_pos.2 rConst_lt_one
  set C0 : ℝ := 10 * Real.sqrt 2 * lam * (8 / (1 - rConst)) with hC0
  obtain ⟨L, hL⟩ : ∃ L, C0 * sScale L ≤ 1 / 4 := by
    have h1 : Tendsto (fun n => C0 * sScale n) atTop (𝓝 (C0 * 0)) :=
      sScale_tendsto_zero.const_mul C0
    rw [mul_zero] at h1
    have h2 : ∀ᶠ n in atTop, C0 * sScale n < 1 / 4 :=
      h1.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨L, hL⟩ := h2.exists
    exact ⟨L, hL.le⟩
  refine ⟨(wordsOfLen L).image (fun u => gam c (lift L (xVec u))), ?_⟩
  rintro ⟨T, hTfd, hTn, hTF⟩
  let S : ℕ → (XSpace →L[ℝ] XSpace) :=
    fun k => c⁻¹ • (sndG c).comp (T.comp ((gam c).comp (lift k)))
  have hSapply : ∀ k y, S k y = c⁻¹ • sndG c (T (gam c (lift k y))) := fun k y => rfl
  have hgl : ∀ k {y : XSpace}, y ∈ Ek k → ‖gam c (lift k y)‖ ≤ c * ‖y‖ := by
    intro k y hy
    rw [norm_gam, qSum_lift k hy, norm_lift k hy, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
    exact max_le (by nlinarith [norm_nonneg y]) le_rfl
  have hA : ∀ k {y : XSpace}, y ∈ Ek k → ‖S k y‖ ≤ lam * ‖y‖ := by
    intro k y hy
    rw [hSapply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0)]
    have h1 : ‖sndG c (T (gam c (lift k y)))‖ ≤ lam * (c * ‖y‖) := by
      calc ‖sndG c (T (gam c (lift k y)))‖ ≤ ‖T (gam c (lift k y))‖ := norm_sndG_le c _
        _ ≤ ‖T‖ * ‖gam c (lift k y)‖ := T.le_opNorm _
        _ ≤ lam * (c * ‖y‖) := mul_le_mul hTn (hgl k hy) (norm_nonneg _) hlam
    calc c⁻¹ * ‖sndG c (T (gam c (lift k y)))‖ ≤ c⁻¹ * (lam * (c * ‖y‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc0.le)
      _ = lam * ‖y‖ := by field_simp
  have hB : ∀ k, L ≤ k → ∀ u ∈ wordsOfLen L,
      ‖S k (xVec u) - xVec u‖ ≤ c⁻¹ * (1 + 2 * lam) := by
    intro k hk u hu
    have hmL : xVec u ∈ Ek L := xVec_mem_Ek le_rfl hu
    have hmk : xVec u ∈ Ek k := xVec_mem_Ek hk hu
    have hqd : qSum (lift k (xVec u) - lift L (xVec u)) = 0 := by
      rw [map_sub, qSum_lift k hmk, qSum_lift L hmL, sub_self]
    have hnd : ‖lift k (xVec u) - lift L (xVec u)‖ ≤ 2 := by
      calc ‖lift k (xVec u) - lift L (xVec u)‖
          ≤ ‖lift k (xVec u)‖ + ‖lift L (xVec u)‖ := norm_sub_le _ _
        _ = ‖xVec u‖ + ‖xVec u‖ := by rw [norm_lift k hmk, norm_lift L hmL]
        _ ≤ 2 := by linarith [norm_xVec_le_one u]
    have hgd : ‖gam c (lift k (xVec u) - lift L (xVec u))‖ ≤ 2 := by
      rw [norm_gam, hqd, smul_zero, norm_zero]
      exact max_le hnd (by norm_num)
    have hsplit : gam c (lift k (xVec u)) =
        gam c (lift L (xVec u)) + gam c (lift k (xVec u) - lift L (xVec u)) := by
      rw [map_sub]
      abel
    have hsb : sndG c (gam c (lift L (xVec u))) = c • xVec u := by
      rw [sndG_gam, qSum_lift L hmL]
    have hTb : ‖T (gam c (lift L (xVec u))) - gam c (lift L (xVec u))‖ < 1 :=
      hTF _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)
    have hkey : S k (xVec u) - xVec u =
        c⁻¹ • (sndG c (T (gam c (lift L (xVec u))) - gam c (lift L (xVec u)))
          + sndG c (T (gam c (lift k (xVec u) - lift L (xVec u))))) := by
      have e1 : sndG c (T (gam c (lift L (xVec u))) - gam c (lift L (xVec u)))
          = sndG c (T (gam c (lift L (xVec u)))) - c • xVec u := by
        rw [map_sub, hsb]
      have e2 : T (gam c (lift k (xVec u))) = T (gam c (lift L (xVec u)))
          + T (gam c (lift k (xVec u) - lift L (xVec u))) := by
        rw [← map_add, ← hsplit]
      rw [hSapply, e2, e1, map_add]
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
      abel
    rw [hkey, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc0.le)
    calc ‖sndG c (T (gam c (lift L (xVec u))) - gam c (lift L (xVec u)))
          + sndG c (T (gam c (lift k (xVec u) - lift L (xVec u))))‖
        ≤ ‖sndG c (T (gam c (lift L (xVec u))) - gam c (lift L (xVec u)))‖
          + ‖sndG c (T (gam c (lift k (xVec u) - lift L (xVec u))))‖ := norm_add_le _ _
      _ ≤ ‖T (gam c (lift L (xVec u))) - gam c (lift L (xVec u))‖
          + ‖T (gam c (lift k (xVec u) - lift L (xVec u)))‖ :=
          add_le_add (norm_sndG_le c _) (norm_sndG_le c _)
      _ ≤ 1 + lam * 2 :=
          add_le_add hTb.le ((T.le_opNorm _).trans (mul_le_mul hTn hgd (norm_nonneg _) hlam))
      _ = 1 + 2 * lam := by ring
  have hCc : ∀ k, L ≤ k → 1 / 2 ≤ beta L (S k) := by
    intro k hk
    have h := beta_ge_of_close L (S k) (hB k hk)
    have h2 : c⁻¹ * (1 + 2 * lam) ≤ 1 / 12 := by
      rw [inv_mul_le_iff₀ hc0]
      linarith
    linarith
  have hD : ∀ k, L ≤ k → |beta L (S k) - beta k (S k)| ≤ 1 / 4 := by
    intro k hk
    have h := abs_beta_sub_le_tele L k hk (S k) hlam (fun n _ hnk y hy => by
      have h1 := hA k (FSet_mem_Ek hnk.le hy)
      calc ‖S k y‖ ≤ lam * ‖y‖ := h1
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left (norm_le_one_of_mem_FSet n hy) hlam
        _ = lam := mul_one _)
    calc |beta L (S k) - beta k (S k)|
        ≤ 10 * Real.sqrt 2 * lam * sScale L * (8 / (1 - rConst)) := h
      _ = C0 * sScale L := by rw [hC0]; ring
      _ ≤ 1 / 4 := hL
  have hLop : FiniteDimensional ℝ (((sndG c).comp T).toLinearMap).range := by
    have hle : (((sndG c).comp T).toLinearMap).range ≤
        (T.toLinearMap.range).map (sndG c).toLinearMap := by
      rintro _ ⟨y, rfl⟩
      exact ⟨T y, ⟨y, rfl⟩, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  obtain ⟨N, hN⟩ := zQ_uniform_small ((sndG c).comp T) hLop (ε := 1 / 8) (by norm_num)
  have hE : |beta (max N L) (S (max N L))| ≤ 1 / 8 := by
    refine abs_beta_le_of_small (max N L) (S (max N L)) fun u hu => ?_
    have hmk : xVec u ∈ Ek (max N L) := xVec_mem_Ek le_rfl hu
    have h1 : S (max N L) (xVec u) =
        ((sndG c).comp T) (c⁻¹ • gam c (lift (max N L) (xVec u))) := by
      rw [hSapply, map_smul]
      rfl
    rw [h1]
    refine hN (max N L) (le_max_left _ _) u hu _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0)]
    calc c⁻¹ * ‖gam c (lift (max N L) (xVec u))‖ ≤ c⁻¹ * (c * ‖xVec u‖) :=
          mul_le_mul_of_nonneg_left (hgl (max N L) hmk) (inv_nonneg.2 hc0.le)
      _ = ‖xVec u‖ := by field_simp
      _ ≤ 1 := norm_xVec_le_one u
  have h1 := hCc (max N L) (le_max_right _ _)
  have h2 := hD (max N L) (le_max_right _ _)
  have h3 : beta L (S (max N L)) ≤
      |beta L (S (max N L)) - beta (max N L) (S (max N L))| + |beta (max N L) (S (max N L))| := by
    have := abs_sub_abs_le_abs_sub (beta L (S (max N L))) (beta (max N L) (S (max N L)))
    linarith [le_abs_self (beta L (S (max N L)))]
  linarith

end P356663

namespace P356663

open MO212566 Filter Topology OMA.S_mo_356663

section Reduction

variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem adjointCover_nonneg (T : StrongDual 𝕜 X →L[𝕜] Y) (r : ℝ) (h : AdjointCover T r) :
    0 ≤ r := by
  obtain ⟨centers, hc⟩ := h
  obtain ⟨c, -, hcr⟩ := hc 0 (by simp)
  exact le_trans (by positivity) hcr

/-- Precomposition with a finite-rank operator has finite rank, after any further map. -/
theorem finiteDimensional_range_comp_precomp (T : StrongDual 𝕜 X →L[𝕜] Y) (R : X →L[𝕜] X)
    (hR : FiniteDimensional 𝕜 R.toLinearMap.range) :
    FiniteDimensional 𝕜 (T.comp (ContinuousLinearMap.precomp 𝕜 R)).toLinearMap.range := by
  set S := T.comp (ContinuousLinearMap.precomp 𝕜 R) with hSdef
  let Φ : StrongDual 𝕜 X →ₗ[𝕜] (R.toLinearMap.range →ₗ[𝕜] 𝕜) :=
    { toFun := fun x' => x'.toLinearMap.comp R.toLinearMap.range.subtype
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker S.toLinearMap := by
    intro x' hx'
    rw [LinearMap.mem_ker] at hx' ⊢
    have h0 : x'.comp R = 0 := by
      ext x
      have := congrArg (fun f => f ⟨R x, LinearMap.mem_range_self _ x⟩) hx'
      simpa [Φ] using this
    simp [hSdef, h0]
  have hfin : FiniteDimensional 𝕜 (StrongDual 𝕜 X ⧸ LinearMap.ker Φ) :=
    Module.Finite.equiv Φ.quotKerEquivRange.symm
  have hrange : S.toLinearMap.range = ((LinearMap.ker Φ).liftQ S.toLinearMap hker).range :=
    (Submodule.range_liftQ _ _ _).symm
  rw [hrange]
  exact LinearMap.finiteDimensional_range _

/-- If `X` has AP and weakly compact subsets of `X` are norm compact, the hypothesis of `main`
holds with `M = 1` for every target space. -/
theorem hyp_of_AP_of_WCC (hAP : AP 𝕜 X) (hS : WCC 𝕜 X)
    (T : StrongDual 𝕜 X →L[𝕜] Y) (hT : WeakStarToWeak T) (r : ℝ) (hr : AdjointCover T r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : StrongDual 𝕜 X →L[𝕜] Y, WeakStarToWeak S ∧
      FiniteDimensional 𝕜 S.toLinearMap.range ∧ ‖T - S‖ ≤ 1 * r + ε := by
  have hr0 := adjointCover_nonneg T r hr
  choose g hg using hT
  have hcont : Continuous
      (fun y' : WeakDual 𝕜 Y => toWeakSpace 𝕜 X (g (WeakDual.toStrongDual y'))) := by
    apply WeakBilin.continuous_of_continuous_eval
    intro x'
    have hfun : (fun y' : WeakDual 𝕜 Y =>
        ((topDualPairing 𝕜 X).flip (toWeakSpace 𝕜 X (g (WeakDual.toStrongDual y')))) x')
        = fun y' : WeakDual 𝕜 Y => y' (T x') := by
      funext y'
      exact (hg (WeakDual.toStrongDual y') x').symm
    rw [hfun]
    exact WeakDual.eval_continuous (T x')
  have hK : IsCompact (g '' Metric.closedBall (0 : StrongDual 𝕜 Y) 1) := by
    apply hS
    have h := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 Y) 1).image hcont
    convert h using 1
    ext z
    constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
      exact ⟨StrongDual.toWeakDual y', hy', rfl⟩
    · rintro ⟨y', hy', rfl⟩
      exact ⟨_, ⟨WeakDual.toStrongDual y', hy', rfl⟩, rfl⟩
  obtain ⟨R, hRfin, hR⟩ := hAP _ hK ε hε
  refine ⟨T.comp (ContinuousLinearMap.precomp 𝕜 R), ?_, ?_, ?_⟩
  · intro y'
    refine ⟨R (g y'), fun x' => ?_⟩
    simp [hg]
  · exact finiteDimensional_range_comp_precomp T R hRfin
  · have hbound : ‖T - T.comp (ContinuousLinearMap.precomp 𝕜 R)‖ ≤ ε := by
      apply ContinuousLinearMap.opNorm_le_bound _ hε.le
      intro x'
      obtain ⟨y', hy1, hy⟩ :=
        exists_dual_vector'' 𝕜 ((T - T.comp (ContinuousLinearMap.precomp 𝕜 R)) x')
      have h1 : y' ((T - T.comp (ContinuousLinearMap.precomp 𝕜 R)) x')
          = x' (g y' - R (g y')) := by
        simp [hg, map_sub]
      have h2 : ‖g y' - R (g y')‖ ≤ ε := by
        have := hR (g y') ⟨y', by simpa using hy1, rfl⟩
        rw [norm_sub_rev]
        exact this.le
      calc ‖(T - T.comp (ContinuousLinearMap.precomp 𝕜 R)) x'‖
          = ‖y' ((T - T.comp (ContinuousLinearMap.precomp 𝕜 R)) x')‖ := by
            rw [hy]; simp
        _ = ‖x' (g y' - R (g y'))‖ := by rw [h1]
        _ ≤ ‖x'‖ * ‖g y' - R (g y')‖ := x'.le_opNorm _
        _ ≤ ‖x'‖ * ε := by gcongr
        _ = ε * ‖x'‖ := mul_comm _ _
    linarith

end Reduction

/-- The counterexample: an `ℓ¹`-sum of renormed sums with scales `m + 1`. -/
abbrev X0 : Type := lp (fun m : ℕ => ↥(Gsp ((m : ℝ) + 1))) 1

theorem AP_ZSp : AP ℝ ZSp := AP.l1sum (fun _ => AP.of_finiteDimensional)

theorem WCC_ZSp : WCC ℝ ZSp := WCC.l1sum (fun _ => WCC.of_finiteDimensional)

theorem AP_Gsp (c : ℝ) : AP ℝ (Gsp c) :=
  AP.transfer (gam c) (fstG c) (gam_fstG c) AP_ZSp

theorem WCC_Gsp (c : ℝ) : WCC ℝ (Gsp c) :=
  WCC.transfer (gam c) (fstG c) (gam_fstG c) WCC_ZSp

theorem AP_X0 : AP ℝ X0 := AP.l1sum (fun _ => AP_Gsp _)

theorem WCC_X0 : WCC ℝ X0 := WCC.l1sum (fun _ => WCC_Gsp _)

section Coord

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Bounded approximations on an `ℓ¹`-sum restrict to each summand, with the same bound. -/
theorem bap_coord (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ K : Set (lp E 1), IsCompact K → ∀ ε > (0 : ℝ),
      ∃ S : lp E 1 →L[ℝ] lp E 1, FiniteDimensional ℝ S.toLinearMap.range ∧
        ‖S‖ ≤ B ∧ ∀ x ∈ K, ‖S x - x‖ < ε)
    (m : ℕ) (Fs : Finset (E m)) :
    ∃ T : E m →L[ℝ] E m, FiniteDimensional ℝ T.toLinearMap.range ∧ ‖T‖ ≤ B ∧
      ∀ b ∈ Fs, ‖T b - b‖ < 1 := by
  have hJn : ∀ b : E m, ‖lp.singleContinuousLinearMap ℝ E 1 m b‖ = ‖b‖ :=
    fun b => lp.norm_single (by norm_num) m b
  have hπn : ∀ y : lp E 1, ‖lp.evalCLM ℝ E 1 m y‖ ≤ ‖y‖ :=
    fun y => lp.norm_apply_le_norm (by norm_num) y m
  have hπJ : ∀ b : E m, lp.evalCLM ℝ E 1 m (lp.singleContinuousLinearMap ℝ E 1 m b) = b :=
    fun b => lp.single_apply_self 1 m b
  have hKc : IsCompact ((lp.singleContinuousLinearMap ℝ E 1 m) '' (Fs : Set (E m))) :=
    (Fs.finite_toSet.isCompact).image (lp.singleContinuousLinearMap ℝ E 1 m).continuous
  obtain ⟨S, hSfd, hSn, hS⟩ := hB _ hKc 1 one_pos
  refine ⟨(lp.evalCLM ℝ E 1 m).comp (S.comp (lp.singleContinuousLinearMap ℝ E 1 m)),
    fd_range_comp S hSfd _ _, ?_, fun b hb => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hB0
    intro b
    calc ‖((lp.evalCLM ℝ E 1 m).comp (S.comp (lp.singleContinuousLinearMap ℝ E 1 m))) b‖
        ≤ ‖S (lp.singleContinuousLinearMap ℝ E 1 m b)‖ := hπn _
      _ ≤ ‖S‖ * ‖lp.singleContinuousLinearMap ℝ E 1 m b‖ := S.le_opNorm _
      _ ≤ B * ‖b‖ := by rw [hJn]; gcongr
  · have h1 := hS (lp.singleContinuousLinearMap ℝ E 1 m b) ⟨b, hb, rfl⟩
    have h2 : ((lp.evalCLM ℝ E 1 m).comp (S.comp (lp.singleContinuousLinearMap ℝ E 1 m))) b - b
        = lp.evalCLM ℝ E 1 m (S (lp.singleContinuousLinearMap ℝ E 1 m b)
            - lp.singleContinuousLinearMap ℝ E 1 m b) := by
      rw [map_sub, hπJ]
      rfl
    rw [h2]
    exact lt_of_le_of_lt (hπn _) h1

end Coord

theorem not_BAP_X0 : ¬ BAP ℝ X0 := by
  rintro ⟨B, hB1, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (12 * (1 + 2 * B))
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hc : 12 * (1 + 2 * B) ≤ (m : ℝ) + 1 := by linarith
  obtain ⟨Fs, hFs⟩ := core_noBAP B hB0 ((m : ℝ) + 1) hc
  exact hFs (bap_coord (E := fun m : ℕ => ↥(Gsp ((m : ℝ) + 1))) B hB0 hB m Fs)

section Lift

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The projection from the universe lift. -/
noncomputable def downL : ULift.{u} X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := ULift.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by rw [one_mul]; exact le_rfl)

/-- The embedding into the universe lift. -/
noncomputable def upL : X →L[ℝ] ULift.{u} X :=
  LinearMap.mkContinuous
    { toFun := ULift.up
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by rw [one_mul]; exact le_rfl)

theorem downL_upL (x : X) : downL.{u} X (upL.{u} X x) = x := rfl

theorem upL_downL (y : ULift.{u} X) : upL.{u} X (downL.{u} X y) = y := rfl

end Lift

theorem main_false : ¬ (type_of% @OMA.S_mo_356663.main.{u, v}) := by
  intro hmain
  have hAP : AP ℝ (ULift.{u} X0) :=
    AP.transfer (upL.{u} X0) (downL.{u} X0) (upL_downL.{u} X0) AP_X0
  have hW : WCC ℝ (ULift.{u} X0) :=
    WCC.transfer (upL.{u} X0) (downL.{u} X0) (upL_downL.{u} X0) WCC_X0
  have hnB : ¬ BAP ℝ (ULift.{u} X0) := fun h =>
    not_BAP_X0 (BAP.transfer (downL.{u} X0) (upL.{u} X0) (downL_upL.{u} X0) h)
  exact hnB (hmain ℝ (ULift.{u} X0) ⟨1, one_pos, fun Y _ _ _ T hT r hr ε hε =>
    hyp_of_AP_of_WCC hAP hW T hT r hr ε hε⟩)

end P356663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356663.main) :=
  P356663.main_false
