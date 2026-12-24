import OMAStatements.S_finance_gsp_auction_anarchy

/-!
# Pure price of anarchy in generalized second-price auctions

Statement by @SkylerIreland. Proof by @brownjasonlee with Codex.
See Lucier and Paes Leme (arXiv:1011.3268, pp. 8–9), Caragiannis et al.
(arXiv:1201.6429, Section 4) and Ding et al. (arXiv:1305.5404).

Use the three-slot supremum R itself as the comparison constant. An
explicit family of three-slot equilibria supplies the sharp inequality
needed in the proof. Padding supplies the reverse inequality.

For the upper bound retain each pair's own bid and price separately,
so the deviation inequalities survive taking subsets of the assigned
pairs. Choose a smallest violating subset and optimize the matching on
it. Deleting any short chain and reconnecting its two ends must lose
more in the optimum than R times the welfare deleted. These comparisons
also hold for the transposed matching. We normalize the two maxima to
one and orient the chain through the top optimal edge using the first
two deletion inequalities.

The asymmetry of bids and prices matters. For the two orientations we
use different deviations and charge the excess to the lower bound from
three slots. In the final branches the next two assignments are needed
together. A permutation cut locates a bidder crossing a specified
click-rate threshold. Equal click rates are handled separately.

All scalar certificates use exact real arithmetic. The rational 1.259
is only an auxiliary lower bound for R.
-/

namespace Auction

/-- Necessary inequalities from deleting short paths along an optimal permutation. -/
structure Data (R b c r s u t : ℝ) : Prop where
  Rlo : 1.259 ≤ R
  Rhi : R ≤ 2
  b0 : 0 < b
  c0 : 0 < c
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  u0 : 0 ≤ u
  t1 : t ≤ 1
  b1 : b < 1
  c1 : c < 1
  s1 : s ≤ 1
  u1 : u ≤ 1
  rc : r < c
  bt : b < t
  bc : 1 ≤ b + c
  st : t-b ≤ s*t
  d0 : (1-r)*(1-b) > (R-1)*b
  d1 : (1-c)*(1-t) > (R-1)*c
  d01 : 1+c*t-r*(t-b) > R*(b+c)
  d12 : 1+c*t-(1-s)*u > R*(c+s*t)
  d012 : 1+c*t+s*u-r*(u-b) > R*(b+c+s*t)
  gap : ∀ {t h : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ h → h ≤ 1 →
    0 ≤ R - 1 - t + t^2 + h*t*(R-1-t) + h^2*t

end Auction

namespace Auction
open OMA.S_finance_gsp_auction_anarchy

def Realized (n : ℕ) (r : ℝ) : Prop :=
  ∃ (v a b : Fin n → ℝ) (π : Equiv.Perm (Fin n)), Antitone v ∧ (∀ i, 0 ≤ v i) ∧
    Antitone a ∧ (∀ k, 0 ≤ a k) ∧ IsEquilibrium v a b π ∧ 0 < ∑ k, a k * v (π k) ∧
      r = (∑ k, a k * v k) / ∑ k, a k * v (π k)

private theorem nb_nonneg_rp {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (π : Equiv.Perm (Fin n)) (k : Fin n) : 0 ≤ nb b π k := by
  unfold nb
  split
  · apply hb
  · exact le_rfl

theorem bounded (n : ℕ) : BddAbove {r | Realized n r} := by
  refine ⟨2, ?_⟩
  rintro r ⟨v, a, b, π, _, hv, ha, ha0, ⟨_, hb, he⟩, hp, rfl⟩
  apply (div_le_iff₀ hp).mpr
  have point (i : Fin n) :
      a i * v i ≤ a (π.symm i) * v (π (π.symm i)) + a i * v (π i) := by
    rw [π.apply_symm_apply]
    rcases le_or_gt (π.symm i) i with h | h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (ha h) (hv i))
        (mul_nonneg (ha0 i) (hv (π i)))
    · have hu := (he (π.symm i)).1 i h
      rw [π.apply_symm_apply] at hu
      have hprice := nb_nonneg_rp (fun j => (hb j).1) π (π.symm i)
      linarith only [hu, mul_nonneg (ha0 (π.symm i)) hprice,
        mul_le_mul_of_nonneg_left (hb (π i)).2 (ha0 i)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, π.symm.sum_comp (fun k => a k * v (π k))] at sum
  rwa [two_mul]

-- Padding a final zero slot and zero bidder follows the idea of @Harry-Jing.
private def appendZero {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) v 0

@[simp] private theorem appendZero_last {n : ℕ} (v : Fin n → ℝ) :
    appendZero v (Fin.last n) = 0 := by
  simp [appendZero]

@[simp] private theorem appendZero_cs {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    appendZero v i.castSucc = v i := by
  simp [appendZero]

private theorem appendZero_nn {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ appendZero v i := by
  intro i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simpa using hv i

private theorem appendZero_anti {n : ℕ} {v : Fin n → ℝ} (h : Antitone v) (hv : ∀ i, 0 ≤ v i) :
    Antitone (appendZero v) := by
  intro i j hij
  cases j using Fin.lastCases with
  | last => rw [appendZero_last]; exact appendZero_nn hv i
  | cast j =>
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge hij (Fin.castSucc_lt_last j)).elim
    | cast i => simpa using h (show i ≤ j from hij)

private def appendFixed {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.snoc (α := fun _ => Fin (n + 1)) (fun i => (π i).castSucc) (Fin.last n)
  invFun := Fin.snoc (α := fun _ => Fin (n + 1)) (fun i => (π.symm i).castSucc) (Fin.last n)
  left_inv i := by cases i using Fin.lastCases <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

@[simp] private theorem appendFixed_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    appendFixed π (Fin.last n) = Fin.last n := by
  simp [appendFixed]

@[simp] private theorem appendFixed_cs {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    appendFixed π i.castSucc = (π i).castSucc := by
  simp [appendFixed]

private theorem append_nb {n : ℕ} (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    nb (appendZero b) (appendFixed π) i.castSucc = nb b π i := by
  have hi : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  rw [nb, dif_pos hi, nb]
  split
  next h =>
    change appendZero b (appendFixed π (Fin.castSucc ⟨i.val + 1, h⟩)) = _
    rw [appendFixed_cs, appendZero_cs]
  next h =>
    have hlast : (⟨i.castSucc.val + 1, hi⟩ : Fin (n + 1)) = Fin.last n := by
      ext
      simp
      omega
    rw [hlast]
    simp

private theorem equilibrium_pad {n : ℕ} {a b v : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (ha : ∀ i, 0 ≤ a i) (he : IsEquilibrium v a b π) :
    IsEquilibrium (appendZero v) (appendZero a) (appendZero b) (appendFixed π) := by
  obtain ⟨hπ, hb, hu⟩ := he
  have hb0 := appendZero_nn (fun i => (hb i).1)
  have util (i : Fin n) : 0 ≤ a i * (v (π i) - nb b π i) := by
    apply mul_nonneg (ha i)
    apply sub_nonneg.mpr
    unfold nb
    split
    next h => exact (hπ i ⟨i.val + 1, h⟩ (Nat.le_succ i.val)).trans (hb (π i)).2
    next => exact (hb (π i)).1.trans (hb (π i)).2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    cases j using Fin.lastCases with
    | last =>
      rw [appendFixed_last, appendZero_last]
      apply hb0
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge hij (Fin.castSucc_lt_last j)).elim
      | cast i => simpa using hπ i j hij
  · intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hb i
  · intro i
    cases i using Fin.lastCases with
    | last =>
      constructor
      · intro j _
        rw [appendFixed_last, appendZero_last, appendZero_last, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (appendZero_nn ha j) (sub_nonpos.mpr (hb0 _))
      · exact fun j hj => (not_lt_of_ge (Fin.le_last j) hj).elim
    | cast i =>
      constructor
      · intro j hj
        cases j using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hj).elim
        | cast j => simpa [append_nb] using (hu i).1 j hj
      · intro j hj
        cases j using Fin.lastCases with
        | last => simpa [append_nb] using util i
        | cast j => simpa [append_nb] using (hu i).2 j hj

theorem pad {n : ℕ} {r : ℝ} (hr : Realized n r) : Realized (n + 1) r := by
  obtain ⟨v, a, b, π, hv, hv0, ha, ha0, he, hp, hr⟩ := hr
  have seq : (∑ k, appendZero a k * appendZero v (appendFixed π k)) =
      ∑ k, a k * v (π k) := by
    rw [Fin.sum_univ_castSucc]
    simp
  have sop : (∑ k, appendZero a k * appendZero v k) = ∑ k, a k * v k := by
    rw [Fin.sum_univ_castSucc]
    simp
  exact ⟨appendZero v, appendZero a, appendZero b, appendFixed π, appendZero_anti hv hv0,
    appendZero_nn hv0, appendZero_anti ha ha0, appendZero_nn ha0, equilibrium_pad ha0 he,
    seq.symm ▸ hp, by rw [seq, sop, hr]⟩

theorem pad_le {n : ℕ} (hn : 3 ≤ n) : PoA 3 ≤ PoA n := by
  have hne : {r | Realized 3 r}.Nonempty := by
    refine ⟨1, (fun _ => 1), (fun _ => 1), (fun _ => 0), Equiv.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ => le_rfl
    · intro i; norm_num
    · exact fun _ _ _ => le_rfl
    · intro i; norm_num
    · simp [IsEquilibrium, nb]
    · norm_num
    · norm_num
  refine csSup_le_csSup (bounded n) hne ?_
  intro r hr
  induction n, hn using Nat.le_induction with
  | base => exact hr
  | succ n _ ih => exact pad ih

end Auction

namespace Auction
open OMA.S_finance_gsp_auction_anarchy

private def triplePerm : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem antiTriple {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) :
    Antitone ![x, y, z] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact le_rfl | exact hxy | exact hyz | exact hyz.trans hxy | exact False.elim (by revert hij; decide)

private theorem tripleRealized {t h b c : ℝ} (ht : t ≤ 1) (h0 : 0 ≤ h)
    (hb : 0 ≤ b) (hbt : b ≤ t) (hbc : 1 - c = b) (hth : t * (1 - h) = b)
    (hcap : h ≤ (1 - t) * c) :
    Realized 3 ((1 + t * c + b * h) / (1 + t - b)) := by
  have ht0 := hb.trans hbt
  have hc : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hct : t * c ≤ c - h := by linarith
  have hch : h ≤ c := by linarith [mul_nonneg ht0 hc]
  have hcb : b * c ≤ c - h := (mul_le_mul_of_nonneg_right hbt hc).trans hct
  have hht : b * h ≤ t * h := mul_le_mul_of_nonneg_right hbt h0
  have ha : Antitone ![(1:ℝ), t, b] := antiTriple ht hbt
  have hv : Antitone ![(1:ℝ), c, h] := antiTriple hc1 hch
  refine ⟨![1,c,h], ![1,t,b], ![0,c,h], triplePerm, hv, ?_, ha, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact zero_le_one
    · exact hc
    · exact h0
  · intro i
    fin_cases i
    · exact zero_le_one
    · exact ht0
    · exact hb
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact hch | exact h0 | exact hc | exact False.elim (by revert hij; decide)
    · intro i
      fin_cases i
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hc, le_rfl⟩
      · exact ⟨h0, le_rfl⟩
    · intro i
      fin_cases i <;> constructor <;> intro j hj <;> fin_cases j <;>
        try exact False.elim (by revert hj; decide)
      · change t * (c - 0) ≤ 1 * (c - h)
        simpa using hct
      · change b * (c - 0) ≤ 1 * (c - h)
        simpa using hcb
      · change 1 * (h - c) ≤ t * (h - 0)
        linarith only [hch, mul_nonneg ht0 h0]
      · change b * (h - 0) ≤ t * (h - 0)
        simpa using hht
      · change 1 * (1 - c) ≤ b * (1 - 0)
        simp [hbc]
      · change t * (1 - h) ≤ b * (1 - 0)
        simp [hth]
  · rw [Fin.sum_univ_three]
    change 0 < 1 * c + t * h + b * 1
    linarith [mul_nonneg ht0 h0]
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change _ = (1 * 1 + t * c + b * h) / (1 * c + t * h + b * 1)
    congr 1 <;> linarith

private theorem tripleBound {t h : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hcap : h ≤ (1-t) * (1-t*(1-h))) :
    0 ≤ PoA 3 - 1 - t + t^2 + h*t*(PoA 3-1-t) + h^2*t := by
  have hb := mul_nonneg ht0 (sub_nonneg.mpr hh1)
  have hbt : t * (1 - h) ≤ t := by linarith [mul_nonneg ht0 hh0]
  have hpos : 0 < 1 + t - t * (1-h) := by linarith
  have hw := tripleRealized ht1 hh0 hb hbt (sub_sub_cancel 1 _) rfl hcap
  have hsup : _ ≤ PoA 3 := le_csSup (bounded 3) hw
  linarith only [(div_le_iff₀ hpos).mp hsup]

theorem q_lower : (1.259 : ℝ) ≤ PoA 3 := by
  have hw := tripleRealized (t := 0.55) (h := 8/55) (b := 0.47) (c := 0.53)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact le_trans (by norm_num) (show _ ≤ PoA 3 from le_csSup (bounded 3) hw)

/-- At large t the numerical bound already suffices after completing the square. -/
private theorem largeGap {t h : ℝ} (ht : 0.61 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (0.259 : ℝ) - t + t^2 + h*t*(0.259-t) + h^2*t := by
  have ha : 0 ≤ t - 0.61 := by linarith
  have hb : 0 ≤ t := by linarith
  have hc : 0 ≤ 1 + 0.259 / 2 - 0.61 / 2 - t / 4 := by linarith
  linarith only [ha, mul_nonneg hc (sq_nonneg (t-0.61)),
    mul_nonneg hb (sq_nonneg (h - (t-0.259)/2))]

/-- The scalar loss of the three-cycle, extended beyond its equilibrium region. -/
theorem gap {R t h : ℝ} (hR : R = PoA 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 ≤ R - 1 - t + t^2 + h*t*(R-1-t) + h^2*t := by
  subst R
  have hq : 0.259 ≤ PoA 3 - 1 := by linarith only [q_lower]
  rcases le_total t (PoA 3 - 1) with hsmall | hgt
  · have hd : 0 ≤ PoA 3 - 1 - t := sub_nonneg.mpr hsmall
    exact add_nonneg (add_nonneg (add_nonneg hd (sq_nonneg t))
      (mul_nonneg (mul_nonneg hh0 ht0) hd)) (mul_nonneg (sq_nonneg h) ht0)
  rcases le_total 0.61 t with hlarge | hmid
  · have he := largeGap (h := h) hlarge ht1
    linarith only [he, hq, mul_le_mul_of_nonneg_left hq (mul_nonneg hh0 ht0)]
  let d := (t - (PoA 3 - 1)) / 2
  have hd : 0 ≤ d := by unfold d; linarith
  have hdu : d ≤ 0.1755 := by unfold d; linarith
  have hfac : 1 - t + t^2 ≤ 0.81 := by
    have hlo : 0.259 ≤ t := hq.trans hgt
    linarith only [hlo, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hmid)]
  have hcap : d ≤ (1-t) * (1-t*(1-d)) := by
    have hmin : (0.39:ℝ)^2 ≤ (1-t)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith only [hmin, mul_le_mul_of_nonneg_left hfac hd, hdu]
  have hm := tripleBound ht0 ht1 hd (by linarith) hcap
  have hs := mul_nonneg ht0 (sq_nonneg (h - d))
  unfold d at hm hs
  linarith only [hm, hs]

end Auction

namespace Auction

/-- Comparisons obtained by deleting short chains of the optimal permutation. -/
structure Transport {ι : Type} (R : ℝ) (X Y : ι → ℝ) (P : Equiv.Perm ι) : Prop where
  sorted : ∀ {i j}, X i < X j → Y (P i) ≤ Y (P j)
  d1 : ∀ i, X i * Y (P i) + X (P.symm i) * (Y i - Y (P i)) > R * (X i * Y i)
  d2 : ∀ i j, P i = j → i ≠ j →
    X i * Y j + X j * Y (P j) + X (P.symm i) * (Y i - Y (P j)) >
      R * (X i * Y i + X j * Y j)
  d3 : ∀ i j k, P i = j → P j = k → i ≠ j → i ≠ k → j ≠ k →
    X i * Y j + X j * Y k + X k * Y (P k) + X (P.symm i) * (Y i - Y (P k)) >
      R * (X i * Y i + X j * Y j + X k * Y k)
  d4 : ∀ i j k l, P i = j → P j = k → P k = l →
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    X i * Y j + X j * Y k + X k * Y l + X l * Y (P l) +
        X (P.symm i) * (Y i - Y (P l)) >
      R * (X i * Y i + X j * Y j + X k * Y k + X l * Y l)

end Auction

namespace Auction

variable {ι : Type} {R : ℝ} {X Y : ι → ℝ} {P : Equiv.Perm ι}

/-- Prices may remain after a slot is deleted. All comparisons here are hereditary. -/
structure Market (a v B p : ι → ℝ) : Prop where
  a0 : ∀ i, 0 ≤ a i
  v0 : ∀ i, 0 ≤ v i
  p0 : ∀ i, 0 ≤ p i
  BV : ∀ i, B i ≤ v i
  price : ∀ {i j}, a j < a i → B j ≤ p i
  up : ∀ {i j}, a j < a i → a i * (v j - B i) ≤ a j * (v j - p j)
  down : ∀ {i j}, a j < a i → a j * (v i - p j) ≤ a i * (v i - p i)
  tie : ∀ {i j}, i ≠ j → 0 < a i → a i = a j → B i ≤ p i ∨ B j ≤ p i

def Weak (X Y : ι → ℝ) : Prop :=
  ∀ i j, (X i - X j)*Y j ≤ X i*Y i

theorem Market.weak {B p : ι → ℝ} (M : Market X Y B p) : Weak X Y := by
  intro i j
  by_cases h : X j < X i
  · linarith only [M.up h, mul_le_mul_of_nonneg_left (M.BV i) (M.a0 i),
      mul_nonneg (M.a0 j) (M.p0 j)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (M.v0 j)).trans
      (mul_nonneg (M.a0 i) (M.v0 i))

theorem Weak.flip (W : Weak X Y) : Weak Y X := by
  intro i j
  linarith only [W j i]

theorem Market.rescale {B p : ι → ℝ} (M : Market X Y B p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Market (fun i => a*X i) (fun i => b*Y i) (fun i => b*B i) (fun i => b*p i) := by
  refine ⟨fun i => mul_nonneg ha.le (M.a0 i), fun i => mul_nonneg hb.le (M.v0 i),
    fun i => mul_nonneg hb.le (M.p0 i), fun i => mul_le_mul_of_nonneg_left (M.BV i) hb.le,
    fun h => mul_le_mul_of_nonneg_left (M.price ((mul_lt_mul_iff_right₀ ha).mp h)) hb.le, ?_, ?_, ?_⟩
  · intro i j h
    have e := M.up ((mul_lt_mul_iff_right₀ ha).mp h)
    linarith only [mul_le_mul_of_nonneg_left e (mul_pos ha hb).le]
  · intro i j h
    have e := M.down ((mul_lt_mul_iff_right₀ ha).mp h)
    linarith only [mul_le_mul_of_nonneg_left e (mul_pos ha hb).le]

  · intro i j hij hp he
    have h0 : 0 < X i := pos_of_mul_pos_right hp ha.le
    have heq : X i = X j := mul_left_cancel₀ ha.ne' he
    exact (M.tie hij h0 heq).imp (fun e => mul_le_mul_of_nonneg_left e hb.le)
      (fun e => mul_le_mul_of_nonneg_left e hb.le)

theorem Transport.rescale (D : Transport R X Y P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Transport R (fun i => a*X i) (fun i => b*Y i) P := by
  have hab := mul_pos ha hb
  constructor
  · intro i j h
    exact mul_le_mul_of_nonneg_left (D.sorted ((mul_lt_mul_iff_right₀ ha).mp h)) hb.le
  · intro i
    linarith only [mul_lt_mul_of_pos_left (D.d1 i) hab]
  · intro i j hi ij
    linarith only [mul_lt_mul_of_pos_left (D.d2 i j hi ij) hab]
  · intro i j k hi hj ij ik jk
    linarith only [mul_lt_mul_of_pos_left (D.d3 i j k hi hj ij ik jk) hab]
  · intro i j k l hi hj hk ij ik il jk jl kl
    linarith only [mul_lt_mul_of_pos_left (D.d4 i j k l hi hj hk ij ik il jk jl kl) hab]

theorem Transport.unmatch (D : Transport R X Y P) {i j : ι} (h : Y (P i) < Y (P j)) :
    X i ≤ X j := le_of_not_gt fun e => (D.sorted e).not_gt h

theorem Transport.cut [Fintype ι] (D : Transport R X Y P)
    (i : ι) (h : Y (P i) < Y i) :
    ∃ j, Y j ≤ Y (P i) ∧ Y (P i) < Y (P j) ∧ X i ≤ X j := by
  classical
  let S := Finset.univ.filter fun j => Y (P i) < Y j
  have hs : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hq : P i ∉ S := by simp [S]
  by_contra! hh
  have hin : S.image P.symm ⊆ S := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    have ek : Y (P i) < Y (P (P.symm k)) := by
      simpa only [P.apply_symm_apply] using (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge fun e =>
      (hh (P.symm k) e ek).not_ge (D.unmatch ek)⟩
  have he : S.image P.symm = S := Finset.eq_of_subset_of_card_le hin
    (Finset.card_image_of_injective _ P.symm.injective).ge
  rw [← he] at hs
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hs
  exact hq ((show P i = j by rw [← e, P.apply_symm_apply]).symm ▸ hj)

end Auction

namespace Auction
open Finset

variable {ι : Type}

/-- A permutation preserves a chosen support. -/
private def StableMask (S : Finset ι) (P : Equiv.Perm ι) : Prop :=
  ∀ i, P i ∈ S ↔ i ∈ S

private theorem StableMask.ofMapsTo {S : Finset ι} {P : Equiv.Perm ι}
    (h : ∀ i ∈ S, P i ∈ S) : StableMask S P := by
  have hs : S.map P.toEmbedding = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by simp)
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact h j hj
  intro i
  refine ⟨fun hi => ?_, h i⟩
  rw [← hs] at hi
  obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hi
  exact (P.injective he) ▸ hj

private theorem StableMask.inverse {S : Finset ι} {P : Equiv.Perm ι}
    (hp : StableMask S P) : StableMask S P.symm := by
  intro i
  simpa using (hp (P.symm i)).symm

private theorem transposeSum {S : Finset ι} {P : Equiv.Perm ι}
    (hp : StableMask S P) (X Y : ι → ℝ) :
    (∑ i ∈ S, X i * Y (P i)) = ∑ i ∈ S, Y i * X (P.symm i) := by
  refine Finset.sum_bij (fun i _ => P i) (fun i hi => (hp i).mpr hi)
    (fun _ _ _ _ h => P.injective h) ?_ ?_
  · exact fun j hj => ⟨P.symm j, (hp.inverse j).mpr hj, P.apply_symm_apply j⟩
  · intro i _
    simp [mul_comm]

private structure Critical (R : ℝ) (X Y : ι → ℝ) (S : Finset ι) (P : Equiv.Perm ι) : Prop where
  stable : StableMask S P
  bad : R * (∑ i ∈ S, X i * Y i) < ∑ i ∈ S, X i * Y (P i)
  best : ∀ Q : Equiv.Perm ι, StableMask S Q →
    (∑ i ∈ S, X i * Y (Q i)) ≤ ∑ i ∈ S, X i * Y (P i)
  small : ∀ T : Finset ι, T.card < S.card → ∀ Q : Equiv.Perm ι, StableMask T Q →
    (∑ i ∈ T, X i * Y (Q i)) ≤ R * (∑ i ∈ T, X i * Y i)

variable {R : ℝ} {X Y : ι → ℝ} {S : Finset ι} {P : Equiv.Perm ι}

private theorem Critical.transpose (h : Critical R X Y S P) : Critical R Y X S P.symm := by
  refine ⟨h.stable.inverse, ?_, ?_, ?_⟩
  · rw [← transposeSum h.stable X Y]
    simpa only [mul_comm] using h.bad
  · intro Q hQ
    rw [transposeSum hQ Y X, ← transposeSum h.stable X Y]
    exact h.best Q.symm hQ.inverse
  · intro T ht Q hQ
    rw [transposeSum hQ Y X]
    simpa only [mul_comm] using h.small T ht Q.symm hQ.inverse

private theorem chooseCritical [Fintype ι] (σ : Equiv.Perm ι)
    (bad : (∑ i, X i * Y (σ i)) > R * ∑ i, X i * Y i) :
    ∃ (S : Finset ι) (P : Equiv.Perm ι), Critical R X Y S P := by
  classical
  let sets := Finset.univ.filter fun T : Finset ι =>
    ∃ Q : Equiv.Perm ι, StableMask T Q ∧ R * (∑ i ∈ T, X i * Y i) < ∑ i ∈ T, X i * Y (Q i)
  have hs : sets.Nonempty := ⟨univ, Finset.mem_filter.mpr ⟨mem_univ _, σ, fun i => by simp, bad⟩⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image sets Finset.card hs
  obtain ⟨_, Q, hQ, hv⟩ := Finset.mem_filter.mp ht
  let perms := Finset.univ.filter (StableMask T)
  have hq : Q ∈ perms := Finset.mem_filter.mpr ⟨mem_univ _, hQ⟩
  obtain ⟨U, hu, hmax⟩ := Finset.exists_max_image perms (fun V => ∑ i ∈ T, X i * Y (V i)) ⟨Q, hq⟩
  refine ⟨T, U, (Finset.mem_filter.mp hu).2, hv.trans_le (hmax Q hq), ?_, ?_⟩
  · exact fun V hV => hmax V (Finset.mem_filter.mpr ⟨mem_univ _, hV⟩)
  · intro F hf V hV
    by_contra! hv'
    exact hf.not_ge (hmin F (Finset.mem_filter.mpr ⟨mem_univ _, V, hV, hv'⟩))

private theorem Critical.sorted (h : Critical R X Y S P)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hx : X i < X j) : Y (P i) ≤ Y (P j) := by
  classical
  by_contra! hy
  have hij : i ≠ j := fun e => hx.ne (congrArg X e)
  let Q := (Equiv.swap i j).trans P
  have hQ : StableMask S Q := by
    intro k
    change P (Equiv.swap i j k) ∈ S ↔ k ∈ S
    rw [h.stable, Equiv.swap_apply_def]
    split_ifs with hki hkj
    · simpa [hki, hi] using hj
    · simpa [hkj, hj] using hi
    · exact Iff.rfl
  have he : ∀ k, X k * Y (Q k) = X k * Y (P k) +
      (if k = i then X i * (Y (P j) - Y (P i)) else 0) +
      (if k = j then X j * (Y (P i) - Y (P j)) else 0) := by
    intro k
    by_cases e : k = i
    · subst k; simp [Q, hij]; ring
    by_cases f : k = j
    · subst k; simp [Q, e]; ring
    · simp [Q, e, f, Equiv.swap_apply_of_ne_of_ne e f]
  have hb := h.best Q hQ
  simp only [he, sum_add_distrib, Finset.sum_ite_eq', hi, hj, if_true] at hb
  linarith only [hb, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

private theorem Critical.delete (h : Critical R X Y S P) (D : Finset ι) (first last : ι)
    (hDS : D ⊆ S) (hf : first ∈ D) (hl : last ∈ D)
    (hchain : ∀ i ∈ D, i ≠ last → P i ∈ D ∧ P i ≠ first) :
    (∑ i ∈ D, X i * Y (P i)) + X (P.symm first) * (Y first - Y (P last)) >
      R * (∑ i ∈ D, X i * Y i) := by
  classical
  let a := P.symm first
  have ha : P a = first := P.apply_symm_apply first
  have has : a ∈ S := (h.stable.inverse first).mpr (hDS hf)
  let Q := (Equiv.swap last a).trans P
  have hQS : StableMask S Q := by
    intro k
    change P (Equiv.swap last a k) ∈ S ↔ k ∈ S
    rw [h.stable, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · simp [h1, has, hDS hl]
    · simp [h2, has, hDS hl]
    · exact Iff.rfl
  have hqd : StableMask D Q := by
    apply StableMask.ofMapsTo
    intro i hi
    change P (Equiv.swap last a i) ∈ D
    by_cases e : i = last
    · subst i; rwa [Equiv.swap_apply_left, ha]
    obtain ⟨hpi,hne⟩ := hchain i hi e
    have f : i ≠ a := fun eq => hne ((congrArg P eq).trans ha)
    rwa [Equiv.swap_apply_of_ne_of_ne e f]
  have hlt : (S \ D).card < S.card := by
    apply Finset.card_lt_card
    exact ⟨sdiff_subset, fun hs => (mem_sdiff.mp (hs (hDS hl))).2 hl⟩
  have hv := h.small (S \ D) hlt Q (by intro i; simp only [mem_sdiff, hQS i, hqd i])
  let L := X a * (Y first - Y (P last))
  have he : ∀ i ∈ S \ D, X i * Y (Q i) = X i * Y (P i) - if i = a then L else 0 := by
    intro i hi
    have e : i ≠ last := by intro e; exact (mem_sdiff.mp hi).2 (e.symm ▸ hl)
    by_cases f : i = a
    · subst i; simp [Q, L, ha]; ring
    · simp [Q, f, Equiv.swap_apply_of_ne_of_ne e f]
  have he' : (∑ i ∈ S \ D, X i * Y (Q i)) = (∑ i ∈ S \ D, X i * Y (P i)) - L := by
    rw [sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    by_cases ht : a ∈ D
    · have e : a = last := by by_contra e; exact (hchain a ht e).2 ha
      have hz : L = 0 := by unfold L; rw [← e, ha]; ring
      simp [hz]
    · simp [has, ht]
  rw [he'] at hv
  have hb := h.bad
  rw [← Finset.sum_sdiff hDS, ← Finset.sum_sdiff hDS] at hb
  change _ + L > _
  linarith only [hb, hv]

private def maskPerm (hp : StableMask S P) : Equiv.Perm ↥S :=
  P.subtypePerm (p := fun x => x ∈ S) hp

private theorem Critical.extract (h : Critical R X Y S P) :
    Transport R (fun i => X i.val) (fun i => Y i.val) (maskPerm h.stable) := by
  classical
  constructor
  · intro i j hij
    exact h.sorted i.property j.property hij
  · intro i
    have ht := h.delete {i.val} i.val i.val
      (singleton_subset_iff.mpr i.property) (by simp) (by simp)
      (by intro x hx hn; exact (hn (mem_singleton.mp hx)).elim)
    rw [sum_singleton, sum_singleton] at ht
    exact ht
  · intro i j eij nij
    have pij : P i.val = j.val := congrArg Subtype.val eij
    have hij : i.val ≠ j.val := fun e => nij (Subtype.ext e)
    have ht := h.delete {i.val, j.val} i.val j.val
      (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, i.property, j.property]) (by simp) (by simp)
      (by
        intro x hx hn
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [pij]; exact ⟨by simp, hij.symm⟩
        · exact (hn rfl).elim)
    simp [hij, pij] at ht
    exact ht
  · intro i j k eij ejk nij nik njk
    have pij : P i.val = j.val := congrArg Subtype.val eij
    have pjk : P j.val = k.val := congrArg Subtype.val ejk
    have hij : i.val ≠ j.val := fun e => nij (Subtype.ext e)
    have hik : i.val ≠ k.val := fun e => nik (Subtype.ext e)
    have hjk : j.val ≠ k.val := fun e => njk (Subtype.ext e)
    have ht := h.delete {i.val, j.val, k.val} i.val k.val
      (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, i.property, j.property, k.property]) (by simp) (by simp)
      (by
        intro x hx hn
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [pij]; exact ⟨by simp, hij.symm⟩
        · rw [pjk]; exact ⟨by simp, hik.symm⟩
        · exact (hn rfl).elim)
    simp [hij, hik, hjk, pij, pjk, ← add_assoc] at ht
    exact ht
  · intro i j k l eij ejk ekl nij nik nil njk njl nkl
    have pij : P i.val = j.val := congrArg Subtype.val eij
    have pjk : P j.val = k.val := congrArg Subtype.val ejk
    have pkl : P k.val = l.val := congrArg Subtype.val ekl
    have hij : i.val ≠ j.val := fun e => nij (Subtype.ext e)
    have hik : i.val ≠ k.val := fun e => nik (Subtype.ext e)
    have hil : i.val ≠ l.val := fun e => nil (Subtype.ext e)
    have hjk : j.val ≠ k.val := fun e => njk (Subtype.ext e)
    have hjl : j.val ≠ l.val := fun e => njl (Subtype.ext e)
    have hkl : k.val ≠ l.val := fun e => nkl (Subtype.ext e)
    have ht := h.delete {i.val, j.val, k.val, l.val} i.val l.val
      (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, i.property, j.property, k.property, l.property]) (by simp) (by simp)
      (by
        intro x hx hn
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [pij]; exact ⟨by simp, hij.symm⟩
        · rw [pjk]; exact ⟨by simp, hik.symm⟩
        · rw [pkl]; exact ⟨by simp, hil.symm⟩
        · exact (hn rfl).elim)
    simp [hij, hik, hil, hjk, hjl, hkl, pij, pjk, pkl, ← add_assoc] at ht
    exact ht

theorem transport {ι : Type} [Fintype ι] {R : ℝ} {X Y : ι → ℝ} {σ : Equiv.Perm ι}
    (bad : (∑ i, X i * Y (σ i)) > R * ∑ i, X i * Y i) :
    ∃ (S : Finset ι) (_ : S.Nonempty) (P : Equiv.Perm ↥S),
      Transport R (fun i => X i.val) (fun i => Y i.val) P ∧
      Transport R (fun i => Y i.val) (fun i => X i.val) P.symm := by
  obtain ⟨T, Q, h⟩ := chooseCritical σ bad
  have ht : T.Nonempty := by
    by_contra hn
    have he : T = ∅ := not_nonempty_iff_eq_empty.mp hn
    simpa [he] using h.bad
  exact ⟨T, ht, maskPerm h.stable, h.extract, h.transpose.extract⟩

end Auction

namespace Auction

variable {R b c r s u t P : ℝ}

private theorem fwdGap (H : Data R b c r s u t) :
    0 ≤ R - 1 - (1-b)*t + s*(R*t-b) := by
  have ht := H.b0.trans H.bt
  let h := (t-b)/t
  have hp : h * t = t-b := div_mul_cancel₀ _ ht.ne'
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr H.bt.le) ht.le
  have hs : h ≤ s := (div_le_iff₀ ht).mpr H.st
  have e := H.gap ht.le H.t1 h0 (hs.trans H.s1)
  have L : 0 ≤ R*t-b := by linarith only [ht, H.bt, mul_le_mul_of_nonneg_right H.Rlo ht.le]
  have hx : (h-t)*(h*t) = (h-t)*(t-b) := by rw [hp]
  linarith only [e, mul_le_mul_of_nonneg_right hs L, hx]

private theorem fwdCombo (H : Data R b c r s u t) (hrs : r ≤ s) :
    (1-r) * (R*(b+c)-1-c*t+s*(R*t-b)) < (R-1)*b*(s-r) := by
  have h1 : 0 < 1-r := sub_pos.mpr (H.rc.trans H.c1)
  have p1 := mul_le_mul_of_nonneg_left H.d12.le (sub_nonneg.mpr hrs)
  have p2 := mul_le_mul_of_nonneg_left H.d012.le (sub_nonneg.mpr H.s1)
  rcases hrs.eq_or_lt with he | h
  · linarith only [p1, mul_lt_mul_of_pos_left H.d012
      (show 0 < 1-s from he ▸ h1)]
  · linarith only [p2, mul_lt_mul_of_pos_left H.d12 (sub_pos.mpr h)]

theorem exclude_ge (H : Data R b c r s u t) (hs : c ≤ s) : False := by
  have hrs := H.rc.le.trans hs
  have hr := sub_nonneg.mpr (H.rc.trans H.c1).le
  have hq : 0 ≤ R-1 := by linarith only [H.Rlo]
  have base : 1+b*c ≤ R*(b+c) := by
    have h1 : 0 ≤ (b+c-1)*(3-b-c) :=
      mul_nonneg (sub_nonneg.mpr H.bc) (by linarith only [H.b1, H.c1])
    linarith only [h1, sq_nonneg (b-c), mul_le_mul_of_nonneg_right H.Rlo
      (add_nonneg H.b0.le H.c0.le), H.bc]
  have lower : (R-1)*b*s ≤ R*(b+c)-1-c*t+s*(R*t-b) := by
    have hR : 0 ≤ R*s-c := by linarith only [hs, H.s0, mul_le_mul_of_nonneg_right H.Rlo H.s0]
    linarith only [base, mul_nonneg hR (sub_nonneg.mpr H.bt.le)]
  have hs' : s-r ≤ (1-r)*s := by linarith only [mul_nonneg H.r0 (sub_nonneg.mpr H.s1)]
  linarith only [fwdCombo H hrs, mul_le_mul_of_nonneg_left lower hr,
    mul_le_mul_of_nonneg_left hs' (mul_nonneg hq H.b0.le)]

theorem forward1 (H : Data R b c r s u t) (hrs : r ≤ s) (hsc : s < c)
    (hP : c*P ≤ c-(1-b)) (hbid : u > b → b*(s-r) ≤ s*P) : False := by
  have hr := sub_nonneg.mpr (H.rc.trans H.c1).le
  have hs : 0 < s := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (H.b0.trans H.bt).le, H.st, H.bt]
  have hRt : 0 ≤ R-t := by linarith only [H.t1, H.Rlo]
  have lower : (R-t)*(c-(1-b)) ≤ R*(b+c)-1-c*t+s*(R*t-b) := by
    linarith only [fwdGap H]
  have hub : u > b := by
    by_contra! hu
    have hbc : 0 ≤ c-(1-b) := by linarith only [H.bc]
    linarith only [H.d012, lower, mul_nonneg hRt hbc,
      mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hu)]
  have q : R-1 ≤ (1-r)*(R-t) := by
    linarith only [H.d1, mul_nonneg (sub_nonneg.mpr H.rc.le) hRt]
  have hbid' : b*(s-r) ≤ c-(1-b) := by
    have hP0 : 0 ≤ P := by
      by_contra! h
      linarith only [hbid hub, mul_nonneg H.b0.le (sub_nonneg.mpr hrs),
        mul_neg_of_pos_of_neg hs h]
    exact (hbid hub).trans ((mul_le_mul_of_nonneg_right hsc.le hP0).trans hP)
  linarith only [fwdCombo H hrs, mul_le_mul_of_nonneg_left lower hr,
    mul_le_mul_of_nonneg_left hbid' (mul_nonneg hr hRt),
    mul_le_mul_of_nonneg_right q (mul_nonneg H.b0.le (sub_nonneg.mpr hrs))]

-- A tangent at 13/20 leaves a positive multiple of the squared displacement.
private theorem fwdTangent (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 1/4 - (3/4+t/5)*t*(1-t) - (3/4+t/5)^2*t^3/5 := by
  have h₂ : t^2 ≤ 1 := by linarith only [mul_nonneg (sub_nonneg.mpr ht1) (add_nonneg zero_le_one ht)]
  have h₃ : t^3 ≤ 1 := by linarith only [ht1, mul_le_mul_of_nonneg_right h₂ ht]
  have q : 0 ≤ 18091/31250 - (2/3125)*t - (44/625)*t^2 - t^3/125 := by
    linarith only [ht1, h₂, h₃]
  linarith only [ht, mul_nonneg (sq_nonneg (t-13/20)) q]

private theorem fwdEndpoint (H : Data R b c r s u t) :
    0 ≤ R - 1 - (1-b)*t + R*s*(t-b) + (1/4-t/5)*(1-b)*t := by
  have ht := H.b0.trans H.bt
  have htb := sub_nonneg.mpr H.bt.le
  have mid : 0 ≤ 1/4 - (3/4+t/5)*(1-b)*t + 5/4*s*(t-b) := by
    apply nonneg_of_mul_nonneg_right _ ht
    linarith only [mul_nonneg ht.le (fwdTangent ht.le H.t1),
      sq_nonneg (t-b-2*(3/4+t/5)*t^2/5), mul_le_mul_of_nonneg_right H.st htb]
  have hR : 5/4 ≤ R := by linarith only [H.Rlo]
  linarith only [mid, hR, mul_le_mul_of_nonneg_right hR (mul_nonneg H.s0 htb)]

-- Clearing the denominator turns the chord lower bound into two multiplications.
private theorem fwdChord (H : Data R b c r s u t) {d : ℝ}
    (hd : d ≤ R*s) (hp : c*t*(d-s) ≤ d*(c-(1-b))) :
    (d-s)*(1/4-t/5)*(1-b)*t ≤ (R-1)*s*(R-t)*(c-(1-b)) := by
  have ht := (H.b0.trans H.bt).le
  have hR : 5/4 ≤ R := by linarith only [H.Rlo]
  have hq : 0 ≤ R-1 := by linarith only [hR]
  have hK : 0 ≤ R-t := by linarith only [hR, H.t1]
  have hC : 0 ≤ c-(1-b) := by linarith only [H.bc]
  have hA : 0 ≤ 1/4-t/5 := by linarith only [H.t1]
  have affine : (1-b)*t*(d-s) ≤ (R-(R-1)*t)*s*(c-(1-b)) := by
    linarith only [hp, mul_le_mul_of_nonneg_right hd (mul_nonneg (sub_nonneg.mpr H.t1) hC)]
  have lo : (1/4-t/5)*(R-(R-1)*t) ≤ (R-1)*(R-t) := by
    linarith only [mul_nonneg hA (mul_nonneg hq ht), mul_le_mul_of_nonneg_right hR ht,
      mul_le_mul_of_nonneg_right hR hK]
  linarith only [mul_le_mul_of_nonneg_left affine hA,
    mul_le_mul_of_nonneg_right lo (mul_nonneg H.s0 hC)]

theorem forward2 (H : Data R b c r s u t) (hsr : s < r)
    (hP : c*P ≤ c-(1-b)) (hbid : t*(r-s) ≤ r*P) : False := by
  have ht := (H.b0.trans H.bt).le
  have hs : 0 < s := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h ht, H.st, H.bt]
  have hr := hs.trans hsr
  have hq : 0 < R-1 := by linarith only [H.Rlo]
  let d := min r (R*s)
  have hd : d ≤ R*s := min_le_right _ _
  have hsd : s ≤ d := le_min hsr.le (by linarith only [mul_pos hq hs])
  have hp : c*t*(d-s) ≤ d*(c-(1-b)) := by
    have hdr : d ≤ r := min_le_left _ _
    have hbase : c*t*(r-s) ≤ r*(c-(1-b)) := by
      linarith only [mul_le_mul_of_nonneg_left hbid H.c0.le,
        mul_le_mul_of_nonneg_left hP hr.le]
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_left hbase (hs.le.trans hsd),
      mul_le_mul_of_nonneg_left hdr (mul_nonneg (mul_nonneg H.c0.le ht) hs.le)]
  have bad : R*(b+c)-1-c*t+R*s*t-d*b < 0 := by
    rcases le_total r (R*s) with h | h
    · rw [show d = r from min_eq_left h]
      linarith only [H.d012, mul_nonneg (sub_nonneg.mpr hsr.le) H.u0]
    · rw [show d = R*s from min_eq_right h]
      linarith only [H.d01, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr H.bt.le)]
  have left := mul_nonneg (sub_nonneg.mpr hd) (fwdGap H)
  have right := mul_nonneg (sub_nonneg.mpr hsd) (fwdEndpoint H)
  linarith only [left, right, fwdChord H hd hp, mul_neg_of_pos_of_neg (mul_pos hq hs) bad]

end Auction

namespace Auction

/-! In this orientation the first coordinate is value and the second is rate.
The bidder of value r occupies a slot of rate Z whose optimal value is W. -/

private theorem backNear {R b c r s u t h Z W : ℝ} (H : Data R b c r s u t)
    (hh : h ≤ r) (hbZ : b ≤ Z) (hZt : Z ≤ t)
    (hZ1 : (Z-b)*(W-r) > (R-1)*Z*r)
    (hp01 : 1+c*t+r*b+W*(Z-t) > R*(b+c+r*Z))
    (hg : 0 ≤ R-1-(1-b)*t+h*(R*t-b)) : False := by
  have ht0 : 0 < t := H.b0.trans H.bt
  have ht1 : 0 ≤ R-t := by linarith [H.Rlo,H.t1]
  have hq : 0 ≤ R-1 := by linarith [H.Rlo]
  have hZ0 := H.b0.trans_le hbZ
  have hbZ' : b < Z := by
    by_contra! h
    rw [le_antisymm h hbZ] at hZ1
    nlinarith only [hZ1, mul_nonneg (mul_nonneg hq H.b0.le) H.r0]
  have hw : (R-1)*r ≤ W-r := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hbZ')).mp
    linarith only [hZ1,mul_nonneg (mul_nonneg hq H.b0.le) H.r0]
  have hrt : 0 ≤ R*t-b := by nlinarith only [H.bt,mul_nonneg hq ht0.le]
  linarith only [hp01,hg, mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hZt),
    mul_nonneg (sub_nonneg.mpr hh) hrt, mul_nonneg ht1 (sub_nonneg.mpr H.bc)]

private theorem backFar {R b c r s u t h : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hh : 0 ≤ h) (hfar : h ≤ (1-b)*c*r) : False := by
  let d := h/c
  have hdc : d*c=h := div_mul_cancel₀ _ H.c0.ne'
  have hd0 : 0 ≤ d := div_nonneg hh H.c0.le
  have hdc' : d ≤ (1-b)*r := by
    apply (mul_le_mul_iff_left₀ H.c0).mp
    linarith only [hfar,hdc]
  have hdC : d ≤ 1-b := by
    nlinarith only [hdc', mul_nonneg (sub_nonneg.mpr H.b1.le)
      (sub_nonneg.mpr (H.rc.le.trans H.c1.le))]
  have hd1 : 0 < 1-d := by linarith [H.b0]
  have hp : b/(1-d) ≤ 1 := (div_le_iff₀ hd1).mpr (by linarith)
  have hdg := H.gap (div_nonneg H.b0.le hd1.le) hp hd0 (show d ≤ 1 by linarith)
  have hbase : b*(1-b-d^2) ≤ (R-1)*(1-(1-b)*d) := by
    have hg := mul_nonneg hdg (sq_nonneg (1-d))
    field_simp at hg
    apply (mul_le_mul_iff_right₀ hd1).mp
    linarith only [hg]
  have hdt : t*(1-c*d)=b := by
    linarith only [ht,congrArg (fun z : ℝ => t*z) hdc]
  have hgap : 0 ≤ (R-1)+(R-t)*(c-(1-b))-t*(1-b-d^2) := by
    have hpos : 0 < 1-c*d := by
      nlinarith only [hd1, mul_nonneg hd0 (sub_nonneg.mpr H.c1.le)]
    have hcd : 0 ≤ c-(1-b) := by linarith [H.bc]
    have haux : (R-1)*d ≤ (R-t)*(1-c*d) := by
      have hrt : 0 ≤ R-t := by linarith [H.Rlo,H.t1]
      have hq : 0 ≤ R-1 := by linarith [H.Rlo]
      linarith only [H.d1, mul_nonneg hrt (mul_nonneg H.c0.le hd1.le),
        mul_nonneg hq hd1.le]
    apply (mul_nonneg_iff_of_pos_right hpos).mp
    linarith only [hbase, mul_le_mul_of_nonneg_right haux hcd,
      congrArg (fun z : ℝ => z*(1-b-d^2)) hdt]
  have hdt' : t-b = t*c*d := by linarith only [hdt]
  have hr : t*d^2 ≤ r*(t-b) := by
    have hrc : d ≤ r*c := by
      linarith only [hdc',mul_nonneg H.r0 (sub_nonneg.mpr H.bc)]
    rw [hdt']
    linarith only [mul_le_mul_of_nonneg_right hrc (mul_nonneg (H.b0.trans H.bt).le hd0)]
  linarith only [H.d01,hgap,hr]

private theorem backH {R b c r s u t h : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) : h ≤ 0.36 := by
  have hrt : 0 ≤ R-t := by linarith only [H.Rlo, H.t1]
  have hsq : 0.64*(R^2) ≤ 4*(R-1) := by
    nlinarith only [mul_nonneg (show 0 ≤ R-1.25 by linarith [H.Rlo])
      (show 0 ≤ 2-R by linarith [H.Rhi]), H.Rlo]
  have hh : R-1 < (1-h)*(t*(R-t)) := by
    linarith only [H.d1,mul_nonneg (sub_nonneg.mpr H.bc) hrt,
      congrArg (fun z : ℝ => z*(R-t)) ht]
  by_contra! hh'
  linarith only [hh, hsq, sq_nonneg (R-2*t), mul_nonneg
    (sub_nonneg.mpr hh'.le) (mul_nonneg (H.b0.trans H.bt).le hrt)]

private theorem backG {R b c r s u t h : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hh : 0 ≤ h) (hs : h ≤ s) :
    0 ≤ R-1-(1-b)*t+h*(R*t-b) := by
  rw [show b=t*(1-h) by linarith only [ht]]
  linarith only [H.gap (H.b0.trans H.bt).le H.t1 hh (hs.trans H.s1)]

/-- A surplus in the price bound above the threshold 0.205. -/
private theorem backGU {R b c r s u t h : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hh : 0.205 ≤ h) (hh' : h ≤ 0.36) :
    h*b*(2*(h-0.205)^2) ≤ R-1-(1-b)*t+h*(R*t-b) := by
  let A := 0.909-0.659*(h-0.2)
  have h1 : 0 < 1-h := by linarith
  have ht0 := (H.b0.trans H.bt).le
  have hd : A^2 ≤ 4*0.259*(1-h) := by
    dsimp [A]
    nlinarith only [hh,hh',mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hh')]
  have hquad : 0 ≤ 0.259-t*A+(1-h)*t^2 := by
    apply (mul_nonneg_iff_of_pos_left h1).mp
    linarith only [sq_nonneg (2*(1-h)*t-A), hd]
  have ha : 1-0.259*h-h^2+h*(1-h)*(2*(h-0.205)^2) ≤ A := by
    dsimp [A]
    linarith only [hh, sq_nonneg (h-0.2),mul_nonneg (sq_nonneg (h-0.5))
      (sq_nonneg (h-0.205))]
  rw [show b=t*(1-h) by linarith only [ht]]
  linarith only [hquad, mul_le_mul_of_nonneg_right ha ht0, mul_nonneg
    (sub_nonneg.mpr H.Rlo) (show 0 ≤ 1+h*t by
      linarith only [mul_nonneg (show 0 ≤ h by linarith) ht0])]

private theorem backSurplus {R b c r s u t h : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hh : 0 ≤ h) (hs : h ≤ s) (hsr : s < r) (hh' : h ≤ 0.36) :
    ∃ U : ℝ, 0 ≤ U ∧ U ≤ 0.05 ∧
      h*b*U ≤ R-1-(1-b)*t+h*(R*t-b) ∧
      (r-s)*((R*h-(R-1))*s-(R-1)*(r-s)) ≤ r*s*U := by
  have hq : 0 ≤ R-1-0.25 := by linarith only [H.Rlo]
  have hJ : R*h-(R-1) ≤ 1.259*(h-0.205) := by
    linarith only [mul_nonneg (sub_nonneg.mpr H.Rlo) (show 0 ≤ 1-h by linarith)]
  by_cases hl : h ≤ 0.205
  · refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
    · linarith only [backG H ht hh hs]
    have hneg : (R*h-(R-1))*s-(R-1)*(r-s) ≤ 0 := by
      linarith only [mul_nonpos_of_nonpos_of_nonneg (show R*h-(R-1) ≤ 0 by linarith) H.s0,
        mul_nonneg (show 0 ≤ R-1 by linarith only [hq]) (sub_nonneg.mpr hsr.le)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsr.le) hneg]
  · have h0 : 0 ≤ 2*(h-0.205)^2 := by positivity
    have h1 : 2*(h-0.205)^2 ≤ 0.05 := by
      linarith only [hh',mul_nonneg (sub_nonneg.mpr (le_of_not_ge hl))
        (sub_nonneg.mpr hh')]
    refine ⟨_, h0, h1, backGU H ht (le_of_not_ge hl) hh', ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hJ (mul_nonneg H.s0 (sub_nonneg.mpr hsr.le)),
      mul_nonneg hq (sq_nonneg (r-s)), sq_nonneg (0.5*(r-s)-1.259*(h-0.205)*s),
      sq_nonneg ((h-0.205)*s), mul_nonneg (mul_nonneg (sub_nonneg.mpr hsr.le) H.s0) h0]

private theorem backEndpoint {R b c r s u t h B U : ℝ} (H : Data R b c r s u t)
    (hsr : s < r) (hh' : h ≤ 0.36) (hB : 0.5 ≤ B) (hU : 0 ≤ U) :
    (r-s)*((R*h-(R-1))*s-(R-1)*(r-s)+R*(1-h)*(s/2)) ≤
      r*(s*U+s/2*(B-U)) := by
  have hR : 1 - R*(1-h)/2 ≤ 0.6 := by
    linarith only [mul_nonneg (show 0 ≤ R-1.25 by linarith [H.Rlo])
      (show 0 ≤ 1-h by linarith),hh']
  linarith only [mul_le_mul_of_nonneg_right hR (mul_nonneg H.s0 (sub_nonneg.mpr hsr.le)),
    mul_nonneg (show 0 ≤ R-1-0.25 by linarith [H.Rlo]) (sq_nonneg (r-s)),
    sq_nonneg ((r-s)-0.7*s), sq_nonneg s, mul_nonneg (mul_nonneg H.r0 H.s0) hU,
    mul_nonneg (mul_nonneg H.r0 H.s0) (sub_nonneg.mpr hB)]

private theorem backBound {R b c r s u t h B U P : ℝ} (H : Data R b c r s u t)
    (hsr : s < r) (hs0 : 0 < s) (hh' : h ≤ 0.36) (hB : 0.5 ≤ B) (hU : 0 ≤ U)
    (hP : 0 ≤ P) (hP' : 2*P ≤ s)
    (hJ : (r-s)*((R*h-(R-1))*s-(R-1)*(r-s)) ≤ r*s*U) :
    (r-s)*((R*h-(R-1))*s-(R-1)*(r-s)+R*(1-h)*P) ≤
      r*(s*U+P*(B-U)) := by
  apply (mul_le_mul_iff_left₀ hs0).mp
  linarith only [mul_le_mul_of_nonneg_right hJ (sub_nonneg.mpr hP'),
    mul_le_mul_of_nonneg_right (backEndpoint H hsr hh' hB hU) hP]

private theorem backLower {R b c r s u t h P B E U : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hh : 0 ≤ h) (hs : h ≤ s)
    (hprice : 1-b+b*P ≤ c) (hpay : t-b+b*P ≤ s*t)
    (hB : B = R-t+(R-1)+h) (hE : E = R*(b+c)-1-c*t+s*(R*t-b))
    (hU : 0 ≤ U) (hU' : U ≤ 0.05)
    (hg : h*b*U ≤ R-1-(1-b)*t+h*(R*t-b)) :
    b*(s*U + P*(B-U)) ≤ E := by
  have h1 : b*P ≤ (s-h)*t := by linarith only [ht,hpay]
  have h2 : 0 ≤ R-1+h-U := by linarith only [H.Rlo,hh,hU']
  have h3 : 0 ≤ R-t := by linarith only [H.Rlo,H.t1]
  rw [hE,hB]
  linarith only [hg,mul_le_mul_of_nonneg_right h1 h2, mul_le_mul_of_nonneg_right hprice h3,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr H.bt.le)) hU,
    congrArg (fun z : ℝ => (s-h)*z) ht]

private theorem backUpper {R b c r s u t E : ℝ} (H : Data R b c r s u t)
    (hsr : s < r) (hE : E = R*(b+c)-1-c*t+s*(R*t-b)) :
    E < b*s*(R-1) := by
  by_cases h : r ≤ R*s
  · linarith only [hE,H.d012, mul_nonneg (sub_nonneg.mpr hsr.le) H.u0,
      mul_le_mul_of_nonneg_left h H.b0.le]
  · linarith only [hE,H.d01,mul_le_mul_of_nonneg_right (le_of_not_ge h)
      (sub_nonneg.mpr H.bt.le)]

private theorem backPrice {R b c r s u t h P Z W : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hh : 0 ≤ h) (hh' : h ≤ 0.36) (hsr : s < r)
    (hZb : Z < b) (hSW : s ≤ W)
    (hZ1 : (Z-b)*(W-r) > (R-1)*Z*r)
    (hdev : t*r*(b-Z)-b*(t-b)*s ≤ b^2*P) (hP : 0 ≤ P) :
    (R-1)*s ≤ (R-t+(R-1)+h)*P := by
  have hq : 0 ≤ R-1-0.25 := by linarith only [H.Rlo]
  have hZ : Z*(r-s+(R-1)*r) ≤ b*(r-s) := by
    linarith only [hZ1,mul_nonneg (sub_nonneg.mpr hSW) (sub_nonneg.mpr hZb.le)]
  have hZ' : r*Z ≤ b*(r-s+0.36*s) := by
    have hpos : 0 < r-s+(R-1)*r := by
      linarith only [hsr, mul_nonneg (show 0 ≤ R-1 by linarith) H.r0]
    have hsub : r*(r-s) ≤ (r-s+0.36*s)*(r-s+(R-1)*r) := by
      linarith only [sq_nonneg ((r-s)-0.6*s),
        mul_nonneg hq (mul_nonneg H.r0 (show 0 ≤ r-s+0.36*s by linarith [H.s0]))]
    apply (mul_le_mul_iff_left₀ hpos).mp
    linarith only [mul_le_mul_of_nonneg_left hZ H.r0,mul_le_mul_of_nonneg_left hsub H.b0.le]
  have ht0 := H.b0.trans H.bt
  have hmin : (0.64-h)*s ≤ (1-h)*P := by
    apply (mul_le_mul_iff_left₀ (mul_pos H.b0 ht0)).mp
    linarith only [hdev, mul_le_mul_of_nonneg_left hZ' ht0.le,
      congrArg (fun z : ℝ => z*b*(s-P)) ht]
  have hmax : (R-1)*(1-h) ≤ (2*(R-1)+h)*(0.64-h) := by
    have hsq := mul_nonneg hh (sub_nonneg.mpr hh')
    by_cases h28 : h ≤ 0.28
    · linarith only [hsq,hh,mul_nonneg (show 0 ≤ R-1 by linarith) (sub_nonneg.mpr h28)]
    · linarith only [hsq,hh',mul_nonneg (show 0 ≤ 2-R by linarith [H.Rhi])
        (sub_nonneg.mpr (le_of_not_ge h28))]
  have hpos : 0 < 1-h := by linarith
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith only [mul_le_mul_of_nonneg_right hmax H.s0,
    mul_le_mul_of_nonneg_left hmin (show 0 ≤ 2*(R-1)+h by linarith),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr H.t1) hP) hpos.le]

private theorem backFinal {R b c r s u t h Z W P B E U : ℝ} (H : Data R b c r s u t)
    (ht : h*t=t-b) (hsr : s < r) (hZu : Z ≤ u) (hW : 0 ≤ W)
    (hdev : t*r*(b-Z)-b*(t-b)*s ≤ b^2*P)
    (hp012 : 1+c*t+s*u+r*b+W*(Z-u) > R*(b+c+s*t+r*Z))
    (hE : E = R*(b+c)-1-c*t+s*(R*t-b))
    (hlo : b*(s*U+P*(B-U)) ≤ E)
    (hbd : (r-s)*((R*h-(R-1))*s-(R-1)*(r-s)+R*(1-h)*P) ≤
      r*(s*U+P*(B-U))) : False := by
  have hru : E < (r-s)*(b-R*Z) := by
    by_cases h : R*Z ≤ u
    · linarith only [H.d012,hE,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hsr.le)]
    · linarith only [hp012,hE, mul_nonneg hW (sub_nonneg.mpr hZu),
        mul_le_mul_of_nonneg_left (le_of_not_ge h) H.s0]
  have hurr : r*(b-R*Z) ≤ b*((R*h-(R-1))*s-(R-1)*(r-s)+R*(1-h)*P) := by
    apply (mul_le_mul_iff_left₀ (H.b0.trans H.bt)).mp
    linarith only [mul_le_mul_of_nonneg_left hdev (show 0 ≤ R by linarith [H.Rlo]),
      congrArg (fun z : ℝ => z*b*R*(s-P)) ht]
  linarith only [mul_lt_mul_of_pos_left hru (H.s0.trans_lt hsr),
    mul_le_mul_of_nonneg_left hurr (sub_nonneg.mpr hsr.le),
    mul_le_mul_of_nonneg_left hbd H.b0.le, mul_le_mul_of_nonneg_left hlo H.r0]

theorem backward {R b c r s u t Z W P : ℝ} (H : Data R b c r s u t)
    (hsr : s < r) (hub : u ≤ b) (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hP : 0 ≤ P) (hprice : 1-b+b*P ≤ c) (hpay : t-b+b*P ≤ s*t)
    (hZ1 : (Z-b)*(W-r) > (R-1)*Z*r)
    (hfar : t < Z → 1-b/t ≤ (1-b)*c*r) (horder : u < Z → s ≤ W)
    (hdev : Z < b → t*r*(b-Z)-b*(t-b)*s ≤ b^2*P)
    (hp01 : 1+c*t+r*b+W*(Z-t) > R*(b+c+r*Z))
    (hp012 : 1+c*t+s*u+r*b+W*(Z-u) > R*(b+c+s*t+r*Z)) :
    False := by
  let h := 1-b/t
  have ht0 := H.b0.trans H.bt
  have ht : h*t = t-b := by
    dsimp [h]
    field_simp
  have hh : 0 < h := pos_of_mul_pos_left (show 0 < h*t by rw [ht]; exact sub_pos.mpr H.bt) ht0.le
  have hs : h ≤ s := (mul_le_mul_iff_left₀ ht0).mp (ht.trans_le H.st)
  by_cases hZt : Z ≤ t
  · by_cases hbZ : b ≤ Z
    · exact backNear H (hs.trans hsr.le) hbZ hZt hZ1 hp01 (backG H ht hh.le hs)
    have hZb : Z < b := lt_of_not_ge hbZ
    have hh' := backH H ht
    let B := R-t+(R-1)+h
    let E := R*(b+c)-1-c*t+s*(R*t-b)
    have hq : 0 < R-1 := by linarith only [H.Rlo]
    have hB : 2*(R-1) ≤ B := by dsimp [B]; linarith only [hh,H.t1]
    have hB' : 0.5 ≤ B := by linarith only [hB,H.Rlo]
    obtain ⟨U,hU,hU',hg,hJ⟩ := backSurplus H ht hh.le hs hsr hh'
    have hlo := backLower H ht hh.le hs hprice hpay (B := B) rfl (E := E) rfl hU hU' hg
    have hhi := backUpper H hsr (E := E) rfl
    have hBp : B*P < (R-1)*s := by
      apply (mul_lt_mul_iff_right₀ H.b0).mp
      have hP' : P ≤ s := by
        by_contra! hg'
        have hhP := mul_lt_mul_of_pos_left hg' H.b0
        linarith only [hhP,hpay,mul_nonneg (sub_nonneg.mpr H.bt.le) (sub_nonneg.mpr H.s1)]
      linarith only [hhi,hlo,mul_nonneg H.b0.le (mul_nonneg (sub_nonneg.mpr hP') hU)]
    have hP' : 2*P ≤ s := by
      apply (mul_le_mul_iff_right₀ hq).mp
      linarith only [hBp, mul_le_mul_of_nonneg_right hB hP]
    by_cases hZu : Z ≤ u
    · exact backFinal H ht hsr hZu hW (hdev hZb) hp012 rfl hlo
        (backBound H hsr (hh.trans_le hs) hh' hB' hU hP hP' hJ)
    · exact (not_le.mpr hBp) (backPrice H ht hh.le hh' hsr hZb
        (horder (lt_of_not_ge hZu)) hZ1 (hdev hZb) hP)
  · exact backFar H ht hh.le (hfar (lt_of_not_ge hZt))

end Auction

namespace Auction

/-- Upper tangents to the concave cubic control the discriminant. -/
private theorem small_bound {h : ℝ} (hh : 0.17 ≤ h) (hh' : h ≤ 0.36) :
    ∃ A : ℝ, 1-0.259*h-1.17*h^2+h^3 ≤ A ∧ A^2 ≤ 4*0.259*(1-h) := by
  by_cases ha : h ≤ 0.21
  · refine ⟨0.921304-0.583*(h-0.18), ?_, ?_⟩
    · linarith only [mul_nonneg (sq_nonneg (h-0.18)) (show 0 ≤ 0.81-h by linarith)]
    · linarith only [hh,ha,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ha)]
  · have hb := le_of_not_ge ha
    refine ⟨0.87775-0.6565*(h-0.25), ?_, ?_⟩
    · linarith only [mul_nonneg (sq_nonneg (h-0.25)) (show 0 ≤ 0.67-h by linarith)]
    · linarith only [hb,hh',mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hh')]

theorem small_gap {R t h : ℝ} (hR : 1.259 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : 0.17 ≤ h) (hh' : h ≤ 0.36) :
    (h - 0.17)*h^2*t ≤ R-1-t+t^2+h*t*(R-1-t)+h^2*t := by
  obtain ⟨A,hA,hd⟩ := small_bound hh hh'
  have h1 : 0 < 1-h := by linarith
  have hquad : 0 ≤ 0.259-t*A+(1-h)*t^2 := by
    apply (mul_nonneg_iff_of_pos_left h1).mp
    linarith only [sq_nonneg (2*(1-h)*t-A), hd]
  linarith only [hquad, mul_le_mul_of_nonneg_right hA ht, hR,
    mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg (show 0 ≤ h by linarith) ht)]

theorem late_gap {R t h : ℝ} (hR : 1.259 ≤ R) (ht : 0.75 ≤ t) (ht' : t ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 0.36) :
    h^3*t ≤ R-1-t+t^2+h*t*(R-1-t)+h^2*t := by
  have h1 : 0 ≤ 1-h := by linarith
  have h0 : 0 ≤ 0.259-0.75+0.75^2+h*0.75*(0.259-0.75)+h^2*0.75-h^3*0.75 := by
    linarith only [hh', mul_nonneg (sub_nonneg.mpr hh') (sq_nonneg (h-0.32))]
  have hinc : 0 ≤ (1-h)*(t+0.75)-1+0.259*h+h^2-h^3 := by
    linarith only [hh', mul_nonneg h1 (sub_nonneg.mpr ht),mul_nonneg (sq_nonneg h) h1]
  linarith only [h0, mul_nonneg hinc (sub_nonneg.mpr ht),hR,
    mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg hh (show 0 ≤ t by linarith))]

end Auction

namespace Auction
variable {R b c r s u t h P : ℝ}

theorem gapH (H : Data R b c r s u t) (ht : h*t=t-b) : h ≤ 0.36 := by
  have hrt : 0 ≤ R-t := by linarith only [H.Rlo, H.t1]
  have hsq : 0.64*(R^2) ≤ 4*(R-1) := by
    linarith only [mul_nonneg (show 0 ≤ R-1.25 by linarith [H.Rlo])
      (show 0 ≤ 2-R by linarith [H.Rhi]), H.Rlo]
  have hh : R-1 < (1-h)*(t*(R-t)) := by
    linarith only [H.d1,mul_nonneg (sub_nonneg.mpr H.bc) hrt,
      congrArg (fun z : ℝ => z*(R-t)) ht]
  by_contra! hh'
  linarith only [hh, hsq, sq_nonneg (R-2*t), mul_nonneg
    (sub_nonneg.mpr hh'.le) (mul_nonneg (H.b0.trans H.bt).le hrt)]

theorem surplus (H : Data R b c r s u t)
    (hb : b < u) (hu : u ≤ t) (eh : h*t=t-b) (h0 : 0 ≤ h) (hh : h ≤ 0.36)
    (hp : 0 ≤ P) (pc : b*P ≤ c-(1-b)) (ps : b*P ≤ (s-h)*t)
    (hd : u-b ≤ u*h*s) :
    t ≤ 0.75 ∧ s ≤ 2.1*h ∧
    R-1-(1-b)*t+h*(R*t-b)+(R-t)*(c-(1-b)) < t*h^3 ∧
    0.66*(b*P)-0.17*(u-b) ≤ R*(b+c+s*t)-(1+c*t+s*u) := by
  have tp := H.b0.trans H.bt
  have bp := mul_nonneg H.b0.le hp
  have sh : 0 ≤ s-h := nonneg_of_mul_nonneg_left (bp.trans ps) tp
  have hs : h ≤ s := sub_nonneg.mp sh
  have gg : 0 ≤ R-1-(1-b)*t+h*(R*t-b) := by
    rw [show b=t*(1-h) by linarith only [eh]]
    linarith only [H.gap tp.le H.t1 h0 (hh.trans (by norm_num))]
  have cc := bp.trans pc
  have dx : u-b ≤ t*h*s := hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu h0) H.s0)
  have e : R-1-(1-b)*t+h*(R*t-b)+(R-t)*(c-(1-b))+0.259*(s-h)*t < h*(u-b) := by
    linarith only [H.d012,mul_nonneg H.r0 (sub_nonneg.mpr hb.le),
      mul_nonneg sh (sub_nonneg.mpr hu),
      mul_nonneg (mul_nonneg sh tp.le) (sub_nonneg.mpr H.Rlo)]
  have cs := mul_nonneg (show 0 ≤ R-t by linarith only [H.Rlo,H.t1]) cc
  have eh2 : h^2 ≤ 0.13 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 0.36+h by linarith only [h0])]
  have high : R-1-(1-b)*t+h*(R*t-b)+(R-t)*(c-(1-b)) < t*h^3 := by
    linarith only [e, mul_le_mul_of_nonneg_left dx h0,
      mul_nonneg (mul_nonneg sh tp.le) (show 0 ≤ 0.259-h^2 by linarith only [eh2])]
  have tt : t ≤ 0.75 := by
    by_contra! th
    have qg := late_gap H.Rlo th.le H.t1 h0 hh
    rw [show b=t*(1-h) by linarith only [eh]] at high cs
    linarith only [qg, high, cs]
  refine ⟨tt, ?_, high, ?_⟩
  · apply (mul_le_mul_iff_right₀ tp).mp
    linarith only [e, cs, gg, mul_le_mul_of_nonneg_left dx h0,
      mul_nonneg (mul_nonneg H.s0 tp.le) (sub_nonneg.mpr eh2), mul_nonneg h0 tp.le]
  have pc' := mul_nonneg (show 0 ≤ R-t-0.5 by linarith only [H.Rlo,tt]) cc
  have aux : (h-0.17)*(u-b) ≤ R-1-(1-b)*t+h*(R*t-b)+0.07*(s-h)*t := by
    by_cases hlo : h ≤ 0.17
    · linarith only [gg, mul_nonneg sh tp.le, mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hlo) (sub_nonneg.mpr hb.le)]
    have a : (h-0.17)*h ≤ 0.07 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+0.19 by linarith only [h0])]
    have g' : (h-0.17)*h^2*t ≤ R-1-(1-b)*t+h*(R*t-b) := by
      rw [show b=t*(1-h) by linarith only [eh]]
      linarith only [small_gap H.Rlo tp.le H.t1 (le_of_not_ge hlo) hh]
    linarith only [g',mul_le_mul_of_nonneg_left dx (sub_nonneg.mpr (le_of_not_ge hlo)),
      mul_nonneg (mul_nonneg sh tp.le) (sub_nonneg.mpr a)]
  linarith only [aux,pc',pc,ps,bp,mul_nonneg sh (sub_nonneg.mpr hu),
    mul_nonneg (mul_nonneg sh tp.le) (sub_nonneg.mpr H.Rlo)]

end Auction

namespace Auction
variable {R b c r s u t h z P v : ℝ}

theorem lowFinish (H : Data R b c r s u t)
    (hb : b < u) (hP : 0 ≤ P)
    (F : 0.66 * (b*P) - 0.17 * (u-b) ≤
      R*(b+c+s*t) - (1+c*t+s*u))
    (uz : u-b+b*P ≤ u*z)
    (vd : v < u)
    (del : 1+c*t+s*u+z*v-r*(v-b) > R*(b+c+s*t+z*u))
    (hy : z < r → (0.205*u*z ≤ (u-b)*z+b*P ∨
      u*((b-v)*r) ≤ b*((u-b)*z+b*P))) : False := by
  have hu := H.b0.trans hb
  have Δ := sub_nonneg.mpr hb.le
  have bp := mul_nonneg H.b0.le hP
  have rz := mul_nonneg H.r0 Δ
  have z0 : 0 ≤ z := nonneg_of_mul_nonneg_right (by linarith only [uz, Δ, bp] : 0 ≤ u*z) hu
  have uz0 := mul_nonneg hu.le z0
  have rho : 0.259 * (u-b) ≤ (R-1)*(u*z) := by
    linarith only [mul_le_mul_of_nonneg_right H.Rlo uz0, uz, bp]
  have good : (b-v)*r ≤ (u-v)*z+b*P → False := by
    intro e
    linarith only [rho,e,F,H.d012,del,rz,Δ]
  by_cases zr : z < r
  · rcases hy zr with hh|hh
    · have a := mul_le_mul_of_nonneg_left F hu.le
      have a' := mul_lt_mul_of_pos_left H.d012 hu
      have aux : 0.17*u*(u-b) ≤ (u-b)*z*u + 0.66*u*(b*P) := by
        linarith only [mul_le_mul_of_nonneg_left hh hu.le, mul_le_mul_of_nonneg_left uz hu.le,
          mul_nonneg Δ uz0, uz0, mul_nonneg hu.le uz0]
      linarith only [a,a',aux,mul_nonneg (mul_nonneg hu.le Δ) (sub_nonneg.mpr zr.le)]
    · apply good
      apply (mul_le_mul_iff_right₀ hu).mp
      have vb : v ≤ b := by
        by_contra! e
        have uv := sub_nonneg.mpr vd.le
        linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e.le) H.r0,
          mul_nonneg uv z0,bp, show (b-v)*r > (u-v)*z+b*P by
            by_contra! e'; exact good e']
      linarith only [hh, mul_nonneg Δ bp, mul_nonneg hu.le (mul_nonneg (sub_nonneg.mpr vb) z0),
        mul_nonneg Δ (mul_nonneg Δ z0)]
  · apply good
    linarith only [bp, mul_nonneg (sub_nonneg.mpr vd.le) (sub_nonneg.mpr (le_of_not_gt zr)),
      mul_nonneg Δ H.r0]

end Auction

namespace Auction
variable {R b c r s u t h z v m y w : ℝ}

theorem short_jump (H : Data R b c r s u t)
    (hb : b < u) (h0 : 0 ≤ h) (hh : h ≤ 0.36) (eh : t*h = t-b)
    (hs : h ≤ s) (sz : s ≤ z) (zc : z ≤ 0.655)
    (vt : v ≤ t) (D : (z-s)*(v-u) > (R-1)*u*z) : False := by
  have tp := H.b0.trans H.bt
  have zp := H.s0.trans sz
  have e : h^2 < (1.259*h-0.259)*z := by
    apply (mul_lt_mul_iff_right₀ tp).mp
    have aux : (z-s)*(v-u) ≤ (z-h)*(t-b) := by
      calc
        _ ≤ (z-s)*(t-b) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr sz)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr H.bt.le)
    linarith only [D,aux,congrArg (fun x => x*h) eh,congrArg (fun x => x*z) eh,
      mul_nonneg (sub_nonneg.mpr H.Rlo) (mul_nonneg (H.b0.trans hb).le zp),
      mul_nonneg (sub_nonneg.mpr hb.le) zp]
  rcases le_total 0 (1.259*h-0.259) with a|a
  · linarith only [e,mul_le_mul_of_nonneg_left zc a,sq_nonneg (h-0.36),hh]
  · exact (sq_nonneg h).not_gt (e.trans_le (mul_nonpos_of_nonpos_of_nonneg a zp))

theorem long_jump (H : Data R b c r s u t)
    (hb : b < u) (h0 : 0.08 ≤ h) (hh : h ≤ 0.36) (eh : t*h = t-b)
    (hs : h ≤ s) (sz : s ≤ z) (z1 : z ≤ 1) (sh : s ≤ 2.1*h)
    (tv : t < v) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (m0 : 0 ≤ m) (m1 : m ≤ 0.43) (qa : 0.259*(m*(1-m)+h) ≥ (1-h)*m^2)
    (qb : 1-h ≤ 1.28*(1-m))
    (my : h ≤ m*y) (mv : (1-m)*v ≤ b) (mw : (1-m)*w ≤ b)
    (D : z*v+y*w+s*(u-w) > R*(z*u+y*v)) : False := by
  have tp := H.b0.trans H.bt
  have vp := tp.trans tv
  have zp := H.s0.trans sz
  have mp : 0 < 1-m := by linarith only [m1]
  have yh : s ≤ y := by linarith only [my, mul_le_mul_of_nonneg_right m1 y0,sh,h0]
  have zd : 0 ≤ 1.259*z-s := by linarith only [zp,sz]
  have E : 0 < v*(z-1.259*y)+w*(y-s)-b*(1.259*z-s) := by
    linarith only [D, mul_nonneg (sub_nonneg.mpr hb.le) zd,
      mul_nonneg (sub_nonneg.mpr H.Rlo)
        (add_nonneg (mul_nonneg zp (H.b0.trans hb).le) (mul_nonneg y0 vp.le))]
  rcases le_total 0 (z-1.259*y) with e|e
  · have pos : 0 < (1.259*m-0.259)*z-0.259*y-m*s := by
      apply (mul_pos_iff_of_pos_left H.b0).mp
      linarith only [mul_pos mp E,mul_le_mul_of_nonneg_right mv e,
        mul_le_mul_of_nonneg_right mw (sub_nonneg.mpr yh)]
    have hmp : 0 < m := lt_of_lt_of_le (by linarith only [h0,my] : 0 < m*y)
      (by simpa using mul_le_mul_of_nonneg_left y1 m0)
    have aa : 0 ≤ 1.259*m-0.259 := by
      by_contra! hn
      linarith only [pos,mul_nonpos_of_nonpos_of_nonneg hn.le zp,y0,mul_nonneg m0 H.s0]
    have bb : 0 < 1.259*m-0.259-0.259*y-m*h := by
      linarith only [pos, mul_le_mul_of_nonneg_left z1 aa, mul_le_mul_of_nonneg_left hs m0]
    linarith only [mul_pos hmp bb,qa,my]
  · have wt : w ≤ 1.28*t := by
      apply (mul_le_mul_iff_right₀ mp).mp
      linarith only [mw,eh,mul_le_mul_of_nonneg_left qb tp.le]
    have aux : 0 < (1.259*h-0.259)*z+0.021-(0.28+h)*h := by
      apply (mul_pos_iff_of_pos_left tp).mp
      have hh0 : 0 ≤ 0.28+h := by linarith only [h0]
      linarith only [E,mul_le_mul_of_nonneg_right wt (sub_nonneg.mpr yh),
        mul_le_mul_of_nonpos_right tv.le e, mul_le_mul_of_nonneg_left y1 tp.le,
        mul_le_mul_of_nonneg_left hs (mul_nonneg tp.le hh0), congrArg (fun x => x*z) eh,
        congrArg (fun x => x*s) eh]
    rcases le_total 0 (1.259*h-0.259) with ha|ha
    · linarith only [aux,mul_le_mul_of_nonneg_left z1 ha,sq_nonneg (h-0.36),hh]
    · linarith only [aux,mul_nonpos_of_nonpos_of_nonneg ha zp,sq_nonneg (h-0.08),h0]

end Auction

namespace Auction

/-- The discriminant of the lower bound on cost is negative on [0,.10].
    The witnesses below are the monomials in the Bernstein basis. -/
private theorem highDiscr {h b : ℝ} (h0 : 0 ≤ h)
    (hq : b^2 - (1 - 0.259*h - h^2 + h^3)*b + 0.259*(1-h) < 0) :
    0.1 ≤ h := by
  by_contra! hz
  have hu := sub_nonneg.mpr hz.le
  linarith only [hq, sq_nonneg (2*b - (1 - 0.259*h - h^2 + h^3)),
    pow_nonneg h0 6, mul_nonneg (pow_nonneg h0 5) hu,
    mul_nonneg (pow_nonneg h0 4) (pow_nonneg hu 2),
    mul_nonneg (pow_nonneg h0 3) (pow_nonneg hu 3),
    mul_nonneg (pow_nonneg h0 2) (pow_nonneg hu 4),
    mul_nonneg h0 (pow_nonneg hu 5), pow_nonneg hu 6]

/-- Any point to the left of the lower root controls both b and 1-c. -/
private theorem highBarrier {A B C b c h L : ℝ}
    (hC : C = 1-b) (hB : 0 ≤ B-b) (hbc : C ≤ c)
    (hcost : b^2 - A*b + 0.259*(1-h) + (B-b)*(c-C) < 0)
    (hL : 0 ≤ L^2 - A*L + 0.259*(1-h)) (hle : 2*L ≤ A) (hup : A ≤ B+L) :
    L ≤ b ∧ c ≤ 1-L := by
  have hbl : L ≤ b := by
    by_contra! hn
    have he : 0 ≤ A - b - L := by linarith
    linarith only [hcost, hL, mul_nonneg hB (sub_nonneg.mpr hbc),
      mul_nonneg (sub_nonneg.mpr hn.le) he]
  refine ⟨hbl, ?_⟩
  by_contra! hn
  have hd : 0 ≤ c - C - (b-L) := by linarith
  linarith only [hcost, hL, mul_nonneg hB hd,
    mul_nonneg (sub_nonneg.mpr hbl) (sub_nonneg.mpr hup)]

private theorem highLeft {h : ℝ} (h0 : 0.1 ≤ h) (h1 : h ≤ 0.36) :
    0 ≤ (0.345:ℝ)^2 - (1 - 0.259*h - h^2 + h^3)*0.345 + 0.259*(1-h) := by
  have a := sub_nonneg.mpr h0
  have b := sub_nonneg.mpr h1
  linarith only [pow_nonneg a 3, mul_nonneg (pow_nonneg a 2) b,
    mul_nonneg a (pow_nonneg b 2), pow_nonneg b 3]

private theorem highSloping {h : ℝ} (h1 : h ≤ 0.36) :
    0 ≤ (0.52-0.62*h)^2 - (1 - 0.259*h - h^2 + h^3)*(0.52-0.62*h) + 0.259*(1-h) := by
  linarith only [sq_nonneg ((h-0.14)^2),
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (h-0.14)),
    sq_nonneg (h-0.14), sq_nonneg (h-0.144)]

/-- At the upper envelope of M, the quintic has positive Bernstein coefficients. -/
private theorem highCurve {h : ℝ} (h0 : 0.1 ≤ h) (h1 : h ≤ 0.36) :
    let D := (0.48 + 0.62*h)^2
    0.259*(D*(1-D)+h) ≥ (1-h)*D^2 := by
  dsimp only
  have a := sub_nonneg.mpr h0
  have b := sub_nonneg.mpr h1
  linarith only [pow_nonneg a 5, mul_nonneg (pow_nonneg a 4) b,
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 3),
    mul_nonneg a (pow_nonneg b 4), pow_nonneg b 5]

private theorem highEnvelope {M h : ℝ} (h0 : 0.1 ≤ h) (h1 : h ≤ 0.36)
    (hm : 0 ≤ M) (hu : M ≤ (0.48 + 0.62*h)^2) :
    0.259*(M*(1-M)+h) ≥ (1-h)*M^2 ∧ 1-h ≤ 1.28*(1-M) := by
  have hp : 0 < h := by linarith
  let D := (0.48 + 0.62*h)^2
  have hd : 0 < D := by unfold D; positivity
  constructor
  · have hv : 0.259*(D*(1-D)+h) ≥ (1-h)*D^2 := highCurve h0 h1
    have hw : 0 ≤ 0.259*h + (1.259-h)*M*D := by
      have : 0 ≤ 1.259 - h := by linarith
      positivity
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_left hv hm,
      mul_nonneg (show 0 ≤ D-M from sub_nonneg.mpr hu) hw]
  · linarith only [hu, h0, h1, mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]

/-- Two supporting lines for the high-slot deviation regime. -/
theorem highGap {R t h b c : ℝ} (hR : 1.259 ≤ R) (ht : 0 < t) (ht1 : t ≤ 0.75)
    (h0 : 0 ≤ h) (h1 : h ≤ 0.36) (hb : b = t*(1-h)) (hc : 0 < c) (hc1 : c < 1)
    (hC : 1-b ≤ c)
    (cost : R-1-(1-b)*t+h*(R*t-b)+(R-t)*(c-(1-b)) < t*h^3) :
    let M := c*(1-b)
    M ≤ 0.43 ∧ 0.259*(M*(1-M)+h) ≥ (1-h)*M^2 ∧
      1-h ≤ 1.28*(1-M) ∧ 0.08 ≤ h ∧ 0.345 ≤ b ∧ c ≤ 0.655 := by
  have hz : 0 < 1-h := by linarith
  have hbn : 0 ≤ 1-b := by linarith only [hC, hc1, ht1, hb, mul_nonneg ht.le h0]
  have hlower : 0.259-(1-b)*t+h*(1.259*t-b)+(1.259-t)*(c-(1-b)) < t*h^3 := by
    linarith only [cost, hR, mul_le_mul_of_nonneg_right hR (mul_nonneg h0 ht.le),
      mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hC)]
  let A := 1 - 0.259*h - h^2 + h^3
  let B := 1.259*(1-h)
  have hB : 0 ≤ B-b := by
    unfold B
    rw [hb, ← sub_mul]
    exact mul_nonneg (by linarith) hz.le
  have hcost : b^2 - A*b + 0.259*(1-h) + (B-b)*(c-(1-b)) < 0 := by
    unfold A B
    rw [hb] at hlower ⊢
    linarith only [mul_lt_mul_of_pos_right hlower hz]
  have hlo : 0.1 ≤ h := by
    apply highDiscr (b := b) h0
    unfold A at hcost
    linarith only [hcost, mul_nonneg hB (sub_nonneg.mpr hC)]
  have hA : 1 - 0.619*h ≤ A := by
    unfold A
    linarith only [mul_nonneg h0 (sub_nonneg.mpr h1), pow_nonneg h0 3]
  have hAB : A ≤ B + 0.101 := by
    unfold A B
    linarith only [h1, mul_nonneg (sq_nonneg h) hz.le]
  obtain ⟨hb',hc'⟩ := highBarrier (A := A) rfl hB hC hcost (highLeft hlo h1)
    (by linarith only [hA, h1]) (by linarith only [hAB])
  obtain ⟨hb'',hc''⟩ := highBarrier (A := A) rfl hB hC hcost (highSloping h1)
    (by linarith only [hA, hlo]) (by linarith only [hAB, h1])
  have hm : c*(1-b) ≤ (0.48 + 0.62*h)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [hc'']) (by linarith only [hb'']) hbn (by positivity)
  obtain ⟨he,hr⟩ := highEnvelope hlo h1 (mul_nonneg hc.le hbn) hm
  refine ⟨?_,he,hr,by linarith, hb', by linarith⟩
  have hu : c*(1-b) ≤ 0.655*0.655 :=
    mul_le_mul (by linarith only [hc']) (by linarith only [hb']) hbn (by norm_num)
  linarith only [hu]

end Auction

namespace Auction
open OMA.S_finance_gsp_auction_anarchy

variable {ι : Type} {R : ℝ} {X Y B p : ι → ℝ} {P : Equiv.Perm ι}

-- Summarize the single deletions at the two ends of the top optimal edge.
private theorem topCuts (hR : R = PoA 3) (W : Weak X Y) (D : Transport R X Y P)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1) (a : ι)
    (ha : X a = 1) (ha' : Y (P a) = 1) :
    Y a < 1 ∧ X (P a) < 1 ∧ 1 ≤ Y a + X (P a) ∧
      (1-X (P.symm a))*(1-Y a) > (R-1)*Y a ∧
      (1-X (P a))*(1-Y (P (P a))) > (R-1)*X (P a) := by
  have h0 := D.d1 a
  have h1 := D.d1 (P a)
  have hw := W a (P a)
  rw [ha, ha'] at h0 hw
  rw [P.symm_apply_apply, ha, ha'] at h1
  have low := q_lower.trans hR.ge
  refine ⟨lt_of_le_of_ne (hy a) ?_, lt_of_le_of_ne (hx (P a)) ?_, ?_, ?_, ?_⟩
  · intro e
    rw [e] at h0
    linarith only [h0, low]
  · intro e
    rw [e] at h1
    linarith only [h1, low]
  · linarith only [hw]
  · linarith only [h0]
  · linarith only [h1]

private theorem topOrientation (hR : R = PoA 3) (W : Weak X Y) (D : Transport R X Y P)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1) (a : ι)
    (ha : X a = 1) (ha' : Y (P a) = 1) :
    0 < (X (P a) - X (P.symm a)) * (Y (P (P a)) - Y a) := by
  obtain ⟨hb, hc, hbc, _⟩ := topCuts hR W D hx hy a ha ha'
  have han : a ≠ P a := by
    intro e
    exact hc.ne ((congrArg X e).symm.trans ha)
  have d := D.d2 a (P a) rfl han
  rw [ha, ha'] at d
  have low := q_lower.trans hR.ge
  have hsum : 0 ≤ (Y a + X (P a) - 1)*(3 - Y a - X (P a)) :=
    mul_nonneg (sub_nonneg.mpr hbc) (by linarith only [hb,hc])
  have base : 1 + Y a * X (P a) ≤ R * (Y a + X (P a)) := by
    linarith only [hsum, sq_nonneg (Y a - X (P a)), hbc,
      mul_le_mul_of_nonneg_right low (zero_le_one.trans hbc)]
  linarith only [d, base]

private theorem makeData (hR : R = PoA 3) (hhi : R ≤ 2) (W : Weak X Y)
    (D : Transport R X Y P) (hx0 : ∀ i, 0 ≤ X i) (hy0 : ∀ i, 0 ≤ Y i)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1)
    (a : ι) (ha : X a = 1) (ha' : Y (P a) = 1)
    (hrc : X (P.symm a) < X (P a)) (hbt : Y a < Y (P (P a))) :
    Data R (Y a) (X (P a)) (X (P.symm a)) (X (P (P a)))
      (Y (P (P (P a)))) (Y (P (P a))) := by
  obtain ⟨hb, hc, hbc, h0, h1⟩ := topCuts hR W D hx hy a ha ha'
  have han : a ≠ P a := by
    intro e
    exact hc.ne ((congrArg X e).symm.trans ha)
  have h2 : a ≠ P (P a) := fun e => hbt.ne (congrArg Y e)
  have h12 : P a ≠ P (P a) := P.injective.ne han
  have hw := W a (P (P a))
  have d := D.d2 a (P a) rfl han
  have d12 := D.d2 (P a) (P (P a)) rfl h12
  have d012 := D.d3 a (P a) (P (P a)) rfl rfl han h2 h12
  rw [ha] at hw
  rw [ha, ha'] at d d012
  rw [P.symm_apply_apply, ha, ha'] at d12
  refine ⟨q_lower.trans hR.ge, hhi, ?_, ?_, hx0 _, hx0 _, ?_, hy _, hb, hc,
    hx _, hy _, hrc, hbt, hbc, ?_, h0, h1, ?_, ?_, ?_, ?_⟩
  · linarith only [hbc, hc]
  · linarith only [hbc, hb]
  · apply hy0
  · linarith only [hw]
  · linarith only [d]
  · linarith only [d12]
  · linarith only [d012]
  · exact fun h e j k => gap hR h e j k

-- The price at a higher slot bounds how much bidder l loses from being below slot j.
private theorem priceDist (M : Market X Y B p) {j k l : ι} (hjk : X j < X k)
    (hlj : X l ≤ X j) : Y l * (X j - X l) ≤ X j * p k := by
  rcases hlj.eq_or_lt with eq | h
  · rw [eq, sub_self, mul_zero]
    exact mul_nonneg (M.a0 j) (M.p0 k)
  · linarith only [M.up h, mul_nonneg (M.a0 l) (M.p0 l),
      mul_le_mul_of_nonneg_left (M.price hjk) (M.a0 j)]

theorem launch [Fintype ι] (hR : R = PoA 3) (hhi : R ≤ 2) (M : Market X Y B p)
    (D : Transport R X Y P) (D' : Transport R Y X P.symm)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1) (a : ι)
    (ha : X a = 1) (ha' : Y (P a) = 1)
    (back : ∀ i : ι, Y i = 1 → X (P.symm i) = 1 →
      Data R (X i) (Y (P.symm i)) (Y (P i)) (Y (P.symm (P.symm i)))
        (X (P.symm (P.symm (P.symm i)))) (X (P.symm (P.symm i))) → False) : False := by
  have sense := topOrientation hR M.weak D hx hy a ha ha'
  rcases (mul_pos_iff.mp sense) with ⟨hrc,hbt⟩ | ⟨hcr,htb⟩
  · have H := makeData hR hhi M.weak D M.a0 M.v0 hx hy a ha ha'
      (sub_pos.mp hrc) (sub_pos.mp hbt)
    have hca : X (P a) < X a := H.c1.trans_eq ha.symm
    have hP : X (P a)*p (P a) ≤ X (P a) - (1-Y a) := by
      have e := M.up hca
      rw [ha, ha'] at e
      linarith only [e, M.BV a]
    rcases lt_or_ge (X (P (P a))) (X (P a)) with hsc | hcs
    · rcases le_or_gt (X (P.symm a)) (X (P (P a))) with hrs | hsr
      · refine forward1 H hrs hsc hP ?_
        intro _
        obtain ⟨j, hj, _, hj'⟩ := D'.cut a (H.rc.trans hca)
        exact (mul_le_mul hj' (sub_le_sub_left hj _) (sub_nonneg.mpr hrs)
          (M.v0 j)).trans (priceDist M hsc (hj.trans hrs))
      · exact forward2 H hsr hP (priceDist M H.rc hsr.le)
    · exact exclude_ge H hcs
  · have e : X (P.symm (P a)) = 1 := by rw [P.symm_apply_apply, ha]
    apply back (P a) ha' e
    apply makeData hR hhi M.weak.flip D' M.v0 M.a0 hy hx (P a) ha' e
    · simpa only [Equiv.symm_symm, P.symm_apply_apply] using sub_neg.mp htb
    · simpa only [P.symm_apply_apply] using sub_neg.mp hcr

end Auction

namespace Auction
variable {ι : Type} {X Y B p : ι → ℝ}

/-- Combining the upward deviation by i with the downward deviation by j.
If j and a have equal rates, one of their bids still bounds j's payment from below. -/
theorem ceilingRate (M : Market Y X B p) (i j a : ι)
    (hi : X i = 1) (hj : Y j = 1) (hja : j ≠ a)
    (hb : 0 < Y i) (hba : Y i < Y a) (ha : Y a ≤ 1) :
    Y a - Y i ≤ Y a * ((1-Y i)*X j) := by
  have hbj : Y i < Y j := by rw [hj]; exact hba.trans_le ha
  have hdown : p j - Y i*p i ≤ (1-Y i)*X j := by
    have hd := M.down hbj
    rw [hj] at hd
    linarith only [hd]
  have hup : Y a - Y i + Y i*p i ≤ Y a*B a := by
    have hu := M.up hba
    rw [hi] at hu
    linarith only [hu]
  have hwin (h : B a ≤ p j) : Y a - Y i ≤ Y a * ((1-Y i)*X j) := by
    linarith only [hup, mul_le_mul_of_nonneg_left h (M.a0 a),
      mul_le_mul_of_nonneg_left hdown (M.a0 a),
      mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hb.le (M.p0 i))]
  rcases ha.eq_or_lt with h | h
  · rcases M.tie hja (hb.trans hbj) (hj.trans h.symm) with hbid | hbid
    · have hu := M.up hbj
      rw [hi,hj] at hu
      rw [h]
      linarith only [hbid, hu, hdown]
    · exact hwin hbid
  · exact hwin (M.price (h.trans_eq hj.symm))

theorem rateFar (M : Market Y X B p) (i j k a : ι)
    (hi : X i = 1) (hj : Y j = 1) (hja : j ≠ a)
    (hb : 0 < Y i) (hbt : Y i < Y k) (hta : Y k < Y a) (ha : Y a ≤ 1) :
    1-Y i/Y k ≤ (1-Y i)*X j*X a := by
  have ht := hb.trans hbt
  have ha0 := ht.trans hta
  have hba := hbt.trans hta
  have h := ceilingRate M i j a hi hj hja hb hba ha
  have hup := M.up hbt
  rw [hi] at hup
  have h1 : Y a*(Y k-Y i) ≤ Y k*X a*(Y a-Y i) := by
    linarith only [mul_le_mul_of_nonneg_left hup ha0.le,
      mul_le_mul_of_nonneg_left (M.price hta) (mul_nonneg ht.le ha0.le),
      mul_le_mul_of_nonneg_left (M.down hba) ht.le,
      mul_nonneg (sub_nonneg.mpr hta.le) (mul_nonneg hb.le (M.p0 i))]
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [sub_mul,div_mul_cancel₀ _ ht.ne']
  apply (mul_le_mul_iff_right₀ ha0).mp
  linarith only [h1, mul_le_mul_of_nonneg_left h (mul_nonneg ht.le (M.v0 a))]

theorem backApply {ι : Type} {X Y B p : ι → ℝ} {P : Equiv.Perm ι} {R : ℝ}
    (M : Market Y X B p) (D : Transport R X Y P)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1)
    (i : ι) (hi : X i = 1) (hj : Y (P i) = 1)
    (H : Data R (Y i) (X (P i)) (X (P.symm i)) (X (P (P i)))
      (Y (P (P (P i)))) (Y (P (P i))))
    (hsr : X (P (P i)) < X (P.symm i)) : False := by
  let a := P.symm i
  let j := P i
  let k := P (P i)
  have hai : a ≠ i := fun e => (H.rc.trans H.c1).ne ((congrArg X e).trans hi)
  have haj : a ≠ j := fun e => H.rc.ne (congrArg X e)
  have hak : a ≠ k := fun e => hsr.ne (congrArg X e.symm)
  have hij : i ≠ j := fun e => H.c1.ne ((congrArg X e.symm).trans hi)
  have hik : i ≠ k := fun e => (hsr.trans (H.rc.trans H.c1)).ne ((congrArg X e.symm).trans hi)
  have hjk : j ≠ k := fun e => (hsr.trans H.rc).ne (congrArg X e.symm)
  have hbj : Y i < Y (P i) := H.b1.trans_eq hj.symm
  have hup := M.up hbj
  rw [hi,hj] at hup
  have hbt := M.up H.bt
  rw [hi] at hbt
  have hub := D.sorted hsr
  rw [P.apply_symm_apply] at hub
  apply backward (Z := Y a) (W := X (P.symm a)) H hsr hub (M.a0 _) (M.v0 _) (M.p0 i)
  · linarith only [hup, M.BV (P i)]
  · linarith only [hbt,mul_le_mul_of_nonneg_left (M.BV k) (M.a0 k)]
  · have d := D.d1 a
    rw [show P a = i from P.apply_symm_apply i] at d
    linarith only [d]
  · exact fun e => rateFar M i j k a hi hj haj.symm H.b0 H.bt e (hy a)
  · intro e
    apply D.unmatch
    rwa [P.apply_symm_apply]
  · intro e
    linarith only [mul_le_mul_of_nonneg_left (M.up e) (M.a0 k),
      mul_nonneg (mul_nonneg (M.a0 k) (M.a0 a)) (M.p0 a),
      mul_le_mul_of_nonneg_left (M.down H.bt) H.b0.le,
      mul_le_mul_of_nonneg_left (M.price H.bt) (mul_nonneg H.b0.le (M.a0 k))]
  · have d := D.d3 a i (P i) (P.apply_symm_apply i) rfl hai haj hij
    rw [hi,hj] at d
    linarith only [d]
  · have d := D.d4 a i (P i) (P (P i)) (P.apply_symm_apply i) rfl rfl hai haj hak hij hik hjk
    rw [hi,hj] at d
    linarith only [d]

end Auction

namespace Auction
variable {ι : Type} {X Y B p : ι → ℝ} {R : ℝ} {P : Equiv.Perm ι}

/-- An inversion across the rate at the fourth vertex forces a high enough bid.
Here the cut is taken in the original optimal permutation. -/
theorem tail_bid [Fintype ι] (M : Market Y X B p) (D : Transport R X Y P)
    (i l : ι) (hb : 0 < Y i) (hu : Y i < Y l) (hr : 1.259 ≤ R)
    (hz : 0 < X l) (hzr : X l < X (P.symm i)) :
    0.205*Y l*X l ≤ (Y l-Y i)*X l+Y i*p i ∨
    Y l*((Y i-Y (P l))*X (P.symm i)) ≤ Y i*((Y l-Y i)*X l+Y i*p i) := by
  have vb : Y (P l) ≤ Y i := by simpa using D.sorted hzr
  rcases vb.eq_or_lt with eb|lb
  · right
    rw [eb,sub_self,zero_mul,mul_zero]
    exact mul_nonneg hb.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) hz.le)
      (mul_nonneg hb.le (M.p0 i)))
  obtain ⟨j,hj,he,hy⟩ := D.cut l (lb.trans hu)
  have y0 := hz.trans_le hy
  have yb : Y j < Y i := hj.trans_lt lb
  have a : Y i * B i ≤ Y i*p l :=
    mul_le_mul_of_nonneg_left (M.price hu) hb.le
  have e := M.down hu
  have up : (Y i-Y j)*X j ≤ Y i*B i := by
    linarith only [M.up yb,mul_nonneg (M.a0 j) (M.p0 j)]
  rcases le_or_gt (Y (P j)) (Y i) with lo|lo
  · have d1 := D.d1 j
    have jj : 1.259 * Y j ≤ Y i := by
      apply (mul_le_mul_iff_right₀ y0).mp
      linarith only [d1, mul_nonpos_of_nonneg_of_nonpos (M.v0 (P.symm j))
        (sub_nonpos.mpr (hj.trans_lt he).le),
        mul_le_mul_of_nonneg_right hr (mul_nonneg y0.le (M.a0 j)),
        mul_le_mul_of_nonneg_left lo y0.le]
    have aux : 0.205 * X l ≤ B i := by
      apply (mul_le_mul_iff_right₀ hb).mp
      have gg : 0.205 * Y i ≤ Y i - Y j := by linarith only [jj,hb]
      linarith only [up, mul_le_mul_of_nonneg_right gg y0.le,
        mul_le_mul_of_nonneg_left hy hb.le]
    left
    linarith only [e, mul_le_mul_of_nonneg_left (aux.trans (M.price hu)) (M.a0 l)]
  · right
    have le : X (P.symm i) ≤ X j :=
      D.unmatch (show Y (P (P.symm i)) < Y (P j) by simpa using lo)
    have hh : (Y i-Y (P l))*X (P.symm i) ≤ Y i*B i :=
      (mul_le_mul (sub_le_sub_left hj (Y i)) le (M.v0 _) (sub_nonneg.mpr yb.le)).trans up
    linarith only [mul_le_mul_of_nonneg_left hh (M.a0 l),
      mul_le_mul_of_nonneg_left e hb.le, mul_le_mul_of_nonneg_left a (M.a0 l)]

end Auction

namespace Auction

variable {ι : Type} {X Y B p : ι → ℝ} {R : ℝ} {P : Equiv.Perm ι}

theorem midStrict (M : Market Y X B p) (i k a : ι)
    (hi : X i = 1) (hk : X k < 1) (hb : 0 < Y i) (ht : Y i < Y k)
    (hne : k ≠ a) : Y k ≠ Y a := by
  intro e
  have up : Y k-Y i+Y i*p i ≤ Y k*p k := by
    rcases M.tie hne (hb.trans ht) e with f|f
    · have d := M.up ht
      rw [hi] at d
      linarith only [d,mul_le_mul_of_nonneg_left f (M.a0 k)]
    · have d := M.up (ht.trans_eq e)
      rw [hi,← e] at d
      linarith only [d,mul_le_mul_of_nonneg_left f (M.a0 k)]
  linarith only [up,M.down ht,mul_pos (sub_pos.mpr ht) (sub_pos.mpr hk)]

theorem reverseData (M : Market Y X B p) (D : Transport R X Y P)
    (i j k l : ι) (hi : X i = 1) (hj : Y j = 1)
    (ej : P j = k) (ek : P k = l)
    (H : Data R (Y i) (X j) (X (P.symm i)) (X k) (Y l) (Y k))
    (hrs : X (P.symm i) ≤ X k) :
    let h := 1-Y i/Y k
    Y i < Y l ∧ Y l < Y k ∧ X k < X j ∧ h*Y k=Y k-Y i ∧
    0 ≤ h ∧ h ≤ 0.36 ∧ h ≤ X k ∧ Y k ≤ 0.75 ∧ X k ≤ 2.1*h ∧
    R-1-(1-Y i)*Y k+h*(R*Y k-Y i)+(R-Y k)*(X j-(1-Y i)) < Y k*h^3 ∧
    0.66*(Y i*p i)-0.17*(Y l-Y i) ≤
      R*(Y i+X j+X k*Y k)-(1+X j*Y k+X k*Y l) := by
  let h := 1-Y i/Y k
  have tp := H.b0.trans H.bt
  have eh : h*Y k=Y k-Y i := by
    dsimp [h]; rw [sub_mul,one_mul,div_mul_cancel₀ _ tp.ne']
  have h0 : 0 ≤ h := nonneg_of_mul_nonneg_left (by rw [eh]; exact sub_nonneg.mpr H.bt.le) tp
  have hs : h ≤ X k := (mul_le_mul_iff_left₀ tp).mp (eh.trans_le H.st)
  have hh := gapH H eh
  have sc : X k < X j := lt_of_not_ge fun e => exclude_ge H e
  have ut : Y l < Y k := by
    have d2 := D.d1 k
    rw [ek,show P.symm k = j by rw [← ej,P.symm_apply_apply]] at d2
    by_contra! e
    linarith only [d2,mul_nonneg (sub_nonneg.mpr sc.le) (sub_nonneg.mpr e),
      mul_nonneg (show 0 ≤ R-1 by linarith only [H.Rlo]) (mul_nonneg H.s0 tp.le)]
  have bu : Y i < Y l := by
    by_contra! e
    have g := H.gap tp.le H.t1 h0 (hs.trans H.s1)
    have ee := congrArg (fun z => z*(h-Y k)) eh
    linarith only [H.d012,g,ee,mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr e),
      mul_nonneg (show 0 ≤ R-Y k by linarith only [H.Rlo,H.t1]) (sub_nonneg.mpr H.bc),
      mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ R*Y k-Y i by
        linarith only [H.bt,mul_le_mul_of_nonneg_right H.Rlo tp.le,tp])]
  have pc : Y i*p i ≤ X j-(1-Y i) := by
    have d := M.up (H.b1.trans_eq hj.symm)
    rw [hi,hj] at d
    linarith only [d,M.BV j]
  have ps : Y i*p i ≤ (X k-h)*Y k := by
    have d := M.up H.bt
    rw [hi] at d
    linarith only [eh,d,mul_le_mul_of_nonneg_left (M.BV k) tp.le]
  have hd : Y l-Y i ≤ Y l*h*X k := by
    apply (mul_le_mul_iff_right₀ tp).mp
    have d := M.up bu
    rw [hi] at d
    linarith only [mul_le_mul_of_nonneg_left d tp.le,
      mul_le_mul_of_nonneg_left (M.price ut) (mul_nonneg tp.le (M.a0 l)),
      mul_le_mul_of_nonneg_left (M.down H.bt) (M.a0 l),
      mul_nonneg (sub_nonneg.mpr ut.le) (mul_nonneg H.b0.le (M.p0 i)),
      congrArg (fun z => z*Y l*X k) eh]
  exact ⟨bu,ut,sc,eh,h0,hh,hs,surplus H bu ut.le eh h0 hh (M.p0 i) pc ps hd⟩

end Auction

namespace Auction
open OMA.S_finance_gsp_auction_anarchy

def ReverseClaim : Prop :=
  ∀ {ι : Type} [Fintype ι] {R : ℝ} {X Y B p : ι → ℝ} {P : Equiv.Perm ι},
    Market X Y B p → Transport R Y X P.symm → (∀ i, X i ≤ 1) → (∀ i, Y i ≤ 1) →
    ∀ i : ι, Y i = 1 → X (P.symm i) = 1 →
      Data R (X i) (Y (P.symm i)) (Y (P i)) (Y (P.symm (P.symm i)))
        (X (P.symm (P.symm (P.symm i)))) (X (P.symm (P.symm i))) → False

variable {ι : Type} {X Y B p : ι → ℝ} {P : Equiv.Perm ι}

private theorem auctionMarket {n : ℕ} {v a b : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (hv0 : ∀ i, 0 ≤ v i)
    (he : IsEquilibrium v a b π) :
    Market a (fun i => v (π i)) (fun i => b (π i)) (nb b π) := by
  have earlier {i j : Fin n} (h : a j < a i) : i < j :=
    lt_of_not_ge fun e => h.not_ge (ha e)
  have price {i j : Fin n} (h : i < j) : b (π j) ≤ nb b π i := by
    have hij : i.val + 1 ≤ j.val := Nat.succ_le_of_lt h
    have hi := lt_of_le_of_lt hij j.isLt
    rw [nb, dif_pos hi]
    exact he.1 _ j hij
  refine ⟨ha0, fun _ => hv0 _, ?_, fun _ => (he.2.1 _).2, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold nb
    split
    · exact (he.2.1 _).1
    · exact le_rfl
  · exact fun h => price (earlier h)
  · exact fun h => (he.2.2 _).1 _ (earlier h)
  · exact fun h => (he.2.2 _).2 _ (earlier h)
  · intro i j hn hi hij
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inr (price h)
    · have e := (he.2.2 j).2 i h
      rw [← hij] at e
      have ep : nb b π j ≤ nb b π i := by
        linarith only [(mul_le_mul_iff_right₀ hi).mp e]
      exact Or.inl ((price h).trans ep)

private theorem topEdge [Fintype ι] [Nonempty ι] (D : Transport (PoA 3) X Y P) :
    ∃ a : ι, (∀ j, X j ≤ X a) ∧ (∀ j, Y j ≤ Y (P a)) := by
  obtain ⟨a, _, h⟩ := Finset.exists_max_image Finset.univ (fun i => X i + Y (P i))
    Finset.univ_nonempty
  refine ⟨a, ?_, ?_⟩
  · intro j
    by_contra! e
    exact (not_lt_of_ge (h j (Finset.mem_univ j))) (add_lt_add_of_lt_of_le e (D.sorted e))
  · intro j
    by_contra! e
    have hj : Y (P a) < Y (P (P.symm j)) := by rwa [P.apply_symm_apply]
    exact (not_lt_of_ge (h (P.symm j) (Finset.mem_univ _)))
      (add_lt_add_of_le_of_lt (D.unmatch hj) hj)

-- The normalized top edge already forces the benchmark to be below 2.
private theorem topBound (M : Market X Y B p) (D : Transport (PoA 3) X Y P)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1) (a : ι)
    (ha : X a = 1) (ha' : Y (P a) = 1) : PoA 3 ≤ 2 := by
  have d := D.d1 a
  have e := D.d1 (P a)
  have w := M.weak a (P a)
  rw [ha, ha'] at d w
  rw [P.symm_apply_apply, ha, ha'] at e
  have core : 1 ≤ Y a + X (P a) := by linarith only [w]
  have hp : 0 ≤ PoA 3 := by linarith only [q_lower]
  linarith only [mul_le_mul_of_nonneg_left core hp, d, e,
    mul_nonneg (M.a0 (P.symm a)) (sub_nonneg.mpr (hy a)),
    mul_nonneg (M.v0 (P (P a))) (sub_nonneg.mpr (hx (P a)))]

private theorem scaleAndLaunch [Fintype ι] [Nonempty ι] (back : ReverseClaim)
    (M : Market X Y B p) (D : Transport (PoA 3) X Y P)
    (D' : Transport (PoA 3) Y X P.symm) : False := by
  obtain ⟨a, hx, hy⟩ := topEdge D
  have hxa : 0 < X a := by
    refine lt_of_le_of_ne (M.a0 _) fun h => ?_
    have e : X (P.symm a) = 0 := le_antisymm ((hx _).trans h.ge) (M.a0 _)
    have d := D.d1 a
    rw [← h, e] at d
    simp at d
  have hya : 0 < Y (P a) := by
    refine lt_of_le_of_ne (M.v0 _) fun h => ?_
    have e : Y a = 0 := le_antisymm ((hy _).trans h.ge) (M.v0 _)
    have d := D.d1 a
    rw [← h, e] at d
    simp at d
  have h1 := inv_pos.mpr hxa
  have h2 := inv_pos.mpr hya
  have x1 : ∀ i, (X a)⁻¹ * X i ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_left (hx i) h1.le).trans_eq (inv_mul_cancel₀ hxa.ne')
  have y1 : ∀ i, (Y (P a))⁻¹ * Y i ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_left (hy i) h2.le).trans_eq (inv_mul_cancel₀ hya.ne')
  have hm := M.rescale h1 h2
  have hd := D.rescale h1 h2
  have hd' := D'.rescale h2 h1
  have hi := topBound hm hd x1 y1 a (inv_mul_cancel₀ hxa.ne') (inv_mul_cancel₀ hya.ne')
  exact launch rfl hi hm hd hd' x1 y1 a (inv_mul_cancel₀ hxa.ne') (inv_mul_cancel₀ hya.ne')
    (back hm hd' x1 y1)

private theorem compareAssignments [Fintype ι] (back : ReverseClaim)
    (M : Market X Y B p) (σ : Equiv.Perm ι) :
    (∑ i, X i * Y (σ i)) ≤ PoA 3 * ∑ i, X i * Y i := by
  by_contra! bad
  obtain ⟨S, hs, Q, d, d'⟩ := transport (X := X) (Y := Y) (σ := σ) bad
  obtain ⟨k, hk⟩ := hs
  let _ : Nonempty ↥S := ⟨⟨k, hk⟩⟩
  have sub : Market (fun i : S => X i.val) (fun i : S => Y i.val)
      (fun i : S => B i.val) (fun i : S => p i.val) :=
    ⟨fun _ => M.a0 _, fun _ => M.v0 _, fun _ => M.p0 _, fun _ => M.BV _,
      fun e => M.price e, fun e => M.up e, fun e => M.down e,
      fun h => M.tie (fun e => h (Subtype.ext e))⟩
  exact scaleAndLaunch back sub d d'

theorem wrap (back : ReverseClaim) : ∀ n : ℕ, 5 ≤ n → PoA n = PoA 3 := by
  intro n hn
  refine le_antisymm ?_ (pad_le (by omega))
  change sSup {r | Realized n r} ≤ PoA 3
  by_cases h : {r | Realized n r}.Nonempty
  · apply csSup_le h
    rintro r ⟨v, a, b, π, _, hv0, ha, ha0, he, hpos, rfl⟩
    apply (div_le_iff₀ hpos).mpr
    simpa only [π.apply_symm_apply] using
      compareAssignments back (auctionMarket ha ha0 hv0 he) π.symm
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    linarith only [q_lower]

end Auction

namespace Auction
variable {ι : Type} [Fintype ι] {X Y B p : ι → ℝ} {R : ℝ} {P : Equiv.Perm ι}

theorem closeReverse (M : Market Y X B p) (D : Transport R X Y P)
    (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1)
    (i : ι) (hi : X i = 1) (hj : Y (P i) = 1)
    (H : Data R (Y i) (X (P i)) (X (P.symm i)) (X (P (P i)))
      (Y (P (P (P i)))) (Y (P (P i)))) : False := by
  let j := P i
  let k := P j
  let l := P k
  let a := P l
  let h := 1-Y i/Y k
  change Data R (Y i) (X j) (X (P.symm i)) (X k) (Y l) (Y k) at H
  rcases lt_or_ge (X k) (X (P.symm i)) with sr | rs
  · exact backApply M D hx hy i hi hj H sr
  obtain ⟨bu,ut,sc,eh,h0,hh,hs,tt,sh,cost,F⟩ :=
    reverseData M D i j k l hi hj rfl rfl H rs
  have tp := H.b0.trans H.bt
  have ub := H.b0.trans bu
  have tk : Y k < 1 := by linarith only [tt]
  have ij : i ≠ j := fun e => H.b1.ne ((congrArg Y e).trans hj)
  have ik : i ≠ k := fun e => H.bt.ne (congrArg Y e)
  have il : i ≠ l := fun e => bu.ne (congrArg Y e)
  have jk : j ≠ k := fun e => tk.ne ((congrArg Y e.symm).trans hj)
  have jl : j ≠ l := fun e => (ut.trans tk).ne ((congrArg Y e.symm).trans hj)
  have kl : k ≠ l := fun e => ut.ne (congrArg Y e.symm)
  have one := D.d1 l
  rw [show P.symm l = k from P.symm_apply_apply k] at one
  change X l * Y a + X k * (Y l - Y a) > R * (X l * Y l) at one
  have z0 : 0 < X l := by
    apply pos_of_mul_pos_right _ ub.le
    have w := M.weak l i
    rw [hi] at w
    linarith only [w,bu]
  have gain : (X l-X k)*(Y a-Y l) > (R-1)*Y l*X l := by
    linarith only [one]
  have profit := mul_pos (mul_pos (show 0 < R-1 by linarith only [H.Rlo]) ub) z0
  rcases lt_or_ge (X l) (X k) with zs|sz
  · have vu : Y a < Y l := by
      by_contra! e
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr zs.le)
        (sub_nonneg.mpr e)).not_gt (profit.trans gain)
    have pu : Y l-Y i+Y i*p i ≤ Y l*X l := by
      have w := M.up bu
      rw [hi] at w
      linarith only [w,mul_le_mul_of_nonneg_left (M.BV l) ub.le]
    have d := D.d4 i j k l rfl rfl rfl ij ik il jk jl kl
    change Y j = 1 at hj
    rw [hi,hj] at d
    have del : 1+X j*Y k+X k*Y l+X l*Y a-X (P.symm i)*(Y a-Y i) >
        R*(Y i+X j+X k*Y k+X l*Y l) := by
      dsimp only [a]
      linarith only [d]
    exact lowFinish H bu (M.p0 i) F pu vu del (tail_bid M D i l H.b0 bu H.Rlo z0)
  have uv : Y l < Y a := by
    by_contra! e
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr sz)
      (sub_nonpos.mpr e)).not_gt (profit.trans gain)
  have ka : k ≠ a := fun e => jl (P.injective e)
  have ja : j ≠ a := fun e => il (P.injective e)
  have la : l ≠ a := fun e => uv.ne (congrArg Y e)
  have va := midStrict M i k a hi (sc.trans H.c1) H.b0 H.bt ka
  obtain ⟨m1,qa,qb,hmin,_,cl⟩ := highGap H.Rlo tp tt h0 hh
    (show Y i = Y k*(1-h) by linarith only [eh]) H.c0 H.c1 (by linarith only [H.bc]) cost
  rcases va.lt_or_gt with tv|vt
  · have jpa : j ≠ P a := fun e => (bu.trans uv).ne (congrArg Y (P.injective e))
    have ma := ceilingRate M i j a hi hj ja H.b0 (bu.trans uv) (hy _)
    have mb : (1-X j*(1-Y i))*Y (P a) ≤ Y i := by
      rcases lt_or_ge (Y i) (Y (P a)) with ha|ha
      · linarith only [ceilingRate M i j (P a) hi hj jpa H.b0 ha (hy _)]
      · linarith only [ha,mul_nonneg (mul_nonneg H.c0.le (sub_nonneg.mpr H.b1.le)) (M.a0 (P a))]
    have my := rateFar M i j k a hi hj ja H.b0 H.bt tv (hy _)
    have d := D.d2 l a rfl la
    rw [show P.symm l = k from P.symm_apply_apply k] at d
    exact long_jump H bu hmin hh (by linarith only [eh]) hs sz (hx _) sh tv
      (M.v0 a) (hx a) (mul_nonneg H.c0.le (sub_nonneg.mpr H.b1.le)) m1 qa qb
      (by change 1-Y i/Y k ≤ X j*(1-Y i)*X a; linarith only [my]) (by linarith only [ma]) mb d
  · have zc : X l ≤ X j := D.unmatch (i:=l) (j:=j) vt
    exact short_jump H bu h0 hh (by linarith only [eh]) hs sz (zc.trans cl) vt.le gain

end Auction

theorem OMA.solution : type_of% @OMA.S_finance_gsp_auction_anarchy.main := by
  apply Auction.wrap
  intro ι inst R X Y B p P M D hx hy i hi hj H
  exact Auction.closeReverse M D hy hx i hi hj H
