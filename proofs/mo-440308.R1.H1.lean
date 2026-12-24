import OMAReductions.R_mo_440308_R1

/-! Ramification, Hensel lifting and the Newton–Puiseux theorem. -/

namespace MO440308.Puiseux
noncomputable section

section
variable {L : Type*} [CommSemiring L]

open PowerSeries in
/-- Substitute $t^N$ for $t$ in a power series. -/
def ramifyPS (N : ℕ) (hN : 0 < N) : PowerSeries L →+* PowerSeries L where
  toFun f := mk fun m => if N ∣ m then coeff (m / N) f else 0
  map_zero' := by ext; simp
  map_add' f g := by ext; simp; split <;> simp
  map_one' := by
    ext m
    rw [coeff_mk, coeff_one, coeff_one]
    split_ifs with h
    all_goals first | rfl | skip
    all_goals
      first | subst m; simp_all | obtain ⟨k, rfl⟩ := h; simp_all [Nat.mul_div_cancel_left _ hN]
  map_mul' f g := by
    ext m
    simp only [coeff_mk, coeff_mul]
    by_cases h : N ∣ m
    · obtain ⟨k, rfl⟩ := h
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hN]
      let e : ℕ × ℕ ↪ ℕ × ℕ :=
        ⟨fun p => (N * p.1, N * p.2), fun p q hp => Prod.ext
          (Nat.eq_of_mul_eq_mul_left hN (congrArg Prod.fst hp))
          (Nat.eq_of_mul_eq_mul_left hN (congrArg Prod.snd hp))⟩
      have sub : (Finset.HasAntidiagonal.antidiagonal k).map e ⊆ Finset.HasAntidiagonal.antidiagonal (N * k) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        exact (mul_add N q.1 q.2).symm.trans
          (congrArg (N * ·) (Finset.HasAntidiagonal.mem_antidiagonal.mp hq))
      rw [← Finset.sum_subset sub, Finset.sum_map]
      · have he (q : ℕ × ℕ) : e q = (N * q.1, N * q.2) := rfl
        simp [he, Nat.mul_div_cancel_left _ hN]
      · rintro ⟨i,j⟩ hij hn
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        split_ifs with hi hj <;> try simp
        obtain ⟨a, rfl⟩ := hi
        obtain ⟨b, rfl⟩ := hj
        exact (hn (Finset.mem_map.mpr ⟨(a,b), Finset.HasAntidiagonal.mem_antidiagonal.mpr
          (Nat.eq_of_mul_eq_mul_left hN ((mul_add N a b).trans hij)), rfl⟩)).elim
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with hi hj <;> try simp
      exact (h ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp) ▸ dvd_add hi hj)).elim

theorem coeff_ramifyPS (N : ℕ) (hN : 0 < N) (f : PowerSeries L) (m : ℕ) :
    PowerSeries.coeff m (ramifyPS N hN f) =
      if N ∣ m then PowerSeries.coeff (m / N) f else 0 :=
  by simp [ramifyPS]

theorem constantCoeff_ramifyPS (N : ℕ) (hN : 0 < N) (f : PowerSeries L) :
    PowerSeries.constantCoeff (ramifyPS N hN f) = PowerSeries.constantCoeff f :=
  by simp [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramifyPS]

theorem ramifyPS_X (N : ℕ) (hN : 0 < N) :
    ramifyPS N hN (PowerSeries.X : PowerSeries L) = PowerSeries.X ^ N := by
  ext m
  rw [coeff_ramifyPS, PowerSeries.coeff_X_pow]
  by_cases h : N ∣ m
  · obtain ⟨k, rfl⟩ := h
    simp [PowerSeries.coeff_X, Nat.mul_div_cancel_left _ hN, hN.ne']
  · simp [h, show m ≠ N from fun e => h (e ▸ dvd_refl _)]

theorem ramifyPS_C (N : ℕ) (hN : 0 < N) (c : L) :
    ramifyPS N hN (PowerSeries.C c) = PowerSeries.C c := by
  ext m
  by_cases h : N ∣ m
  · obtain ⟨k, rfl⟩ := h
    simp [coeff_ramifyPS, PowerSeries.coeff_C, Nat.mul_div_cancel_left _ hN, hN.ne']
  · simp [coeff_ramifyPS, PowerSeries.coeff_C, h, show m ≠ 0 by rintro rfl; simp at h]

theorem ramifyPS_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (ramifyPS (L := L) N hN) := by
  intro f g h
  ext i
  simpa [coeff_ramifyPS, Nat.mul_div_cancel_left _ hN] using
    congrArg (PowerSeries.coeff (N * i)) h

theorem ramifyPS_comp (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (f : PowerSeries L) :
    ramifyPS M hM (ramifyPS N hN f) = ramifyPS (M * N) (Nat.mul_pos hM hN) f := by
  ext m
  by_cases h : M ∣ m
  · obtain ⟨k, rfl⟩ := h
    simp [coeff_ramifyPS, Nat.mul_div_cancel_left _ hM, Nat.mul_dvd_mul_iff_left hM,
      ← Nat.div_div_eq_div_mul]
  · simp [coeff_ramifyPS, h, mt (dvd_trans (dvd_mul_right M N)) h]

end
variable {L : Type*} [Field L]

/-- The canonical embedding of power series into Laurent series. -/
abbrev PowerSeries.toLaurent : PowerSeries L →+* LaurentSeries L :=
  HahnSeries.ofPowerSeries ℤ L

private def stretch (N : ℕ) : ℤ →+ ℤ where
  toFun k := N * k
  map_zero' := mul_zero _
  map_add' := mul_add _

private theorem strictStretch (N : ℕ) (hN : 0 < N) : StrictMono (stretch N) :=
  fun _ _ h => mul_lt_mul_of_pos_left h (show (0 : ℤ) < N by exact_mod_cast hN)

/-- Multiply all Laurent exponents by $N$. -/
def ramifyLS (N : ℕ) (hN : 0 < N) : LaurentSeries L →+* LaurentSeries L :=
  HahnSeries.embDomainRingHom (stretch N) (strictStretch N hN).injective
    (fun _ _ => (strictStretch N hN).le_iff_le)

private theorem atStretch (N : ℕ) (hN : 0 < N) (f : LaurentSeries L) (k : ℤ) :
    (ramifyLS N hN f).coeff (N * k) = f.coeff k :=
  HahnSeries.embDomain_coeff (f := OrderEmbedding.ofStrictMono _ (strictStretch N hN))
    (x := f) (a := k)

private theorem offStretch (N : ℕ) (hN : 0 < N) (f : LaurentSeries L) (k : ℤ)
    (hk : ¬ (N : ℤ) ∣ k) : (ramifyLS N hN f).coeff k = 0 :=
  HahnSeries.embDomain_of_notMem_range
    (f := OrderEmbedding.ofStrictMono _ (strictStretch N hN)) (x := f) (b := k)
    (fun ⟨i, hi⟩ => hk ⟨i, hi.symm⟩)


theorem ramifyLS_single (N : ℕ) (hN : 0 < N) (k : ℤ) (c : L) :
    ramifyLS N hN (HahnSeries.single k c) = HahnSeries.single (N * k) c :=
  HahnSeries.embDomain_single (f := OrderEmbedding.ofStrictMono _ (strictStretch N hN))

theorem ramifyLS_C (N : ℕ) (hN : 0 < N) (c : L) :
    ramifyLS N hN (HahnSeries.C c) = HahnSeries.C c := by
  simp [HahnSeries.C_apply, ramifyLS_single]

theorem ramifyLS_toLaurent (N : ℕ) (hN : 0 < N) (f : PowerSeries L) :
    ramifyLS N hN (PowerSeries.toLaurent f) = PowerSeries.toLaurent (ramifyPS N hN f) := by
  ext k
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨i, rfl⟩ := hk
    rw [atStretch, PowerSeries.toLaurent, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    simp [Int.natAbs_mul, coeff_ramifyPS, Nat.mul_div_cancel_left _ hN,
      show (N : ℤ) * i < 0 ↔ i < 0 by simpa [stretch] using (strictStretch N hN).lt_iff_lt (a := i) (b := 0)]
  · rw [offStretch _ _ _ _ hk, PowerSeries.toLaurent, PowerSeries.coeff_coe]
    split
    · rfl
    · rename_i h
      rw [coeff_ramifyPS, if_neg]
      intro hd
      apply hk
      rw [Int.eq_natAbs_of_nonneg (le_of_not_gt h)]
      exact_mod_cast hd

theorem ramifyLS_comp (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (f : LaurentSeries L) :
    ramifyLS M hM (ramifyLS N hN f) = ramifyLS (M * N) (Nat.mul_pos hM hN) f := by
  have he := f.single_order_mul_powerSeriesPart
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  simp only [map_mul, ramifyLS_single, Nat.cast_mul, mul_assoc]
  change _ * ramifyLS M hM (ramifyLS N hN (PowerSeries.toLaurent _)) =
    _ * ramifyLS _ _ (PowerSeries.toLaurent _)
  rw [ramifyLS_toLaurent, ramifyLS_toLaurent, ramifyLS_toLaurent, ramifyPS_comp]

private theorem stretchOrder (N : ℕ) (hN : 0 < N) (f : LaurentSeries L) (hf : f ≠ 0) :
    (ramifyLS N hN f).order = N * f.order := by
  apply WithTop.coe_injective
  rw [HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero (ramifyLS N hN)).mpr hf)]
  exact (HahnSeries.orderTop_embDomain
    (f := OrderEmbedding.ofStrictMono _ (strictStretch N hN)) (x := f)).trans
      (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]; rfl)


open Polynomial
open Finset.HasAntidiagonal

private theorem correct {g h e : L[X]} (hg : g.Monic) (hh : h.Monic)
    (hc : IsCoprime g h) (he : e.degree < ↑(g.natDegree + h.natDegree)) :
    ∃ a b : L[X], a.degree < g.natDegree ∧ b.degree < h.natDegree ∧
      a * h + g * b = e := by
  obtain ⟨u,v,hu⟩ := hc
  let a := (e * v) %ₘ g
  let b := e * u + ((e * v) /ₘ g) * h
  have ha : a.degree < g.natDegree := by
    rw [← degree_eq_natDegree hg.ne_zero]
    exact degree_modByMonic_lt _ hg
  have eq : a * h + g * b = e := by
    dsimp [a,b]
    linear_combination h * modByMonic_add_div (e * v) g + e * hu
  refine ⟨a,b,ha,?_,eq⟩
  have hh' : (a * h).degree < ↑(g.natDegree + h.natDegree) := by
    rw [degree_mul, degree_eq_natDegree hh.ne_zero, Nat.cast_add]
    exact WithBot.add_lt_add_right (by simp) ha
  have hb : (g * b).degree < ↑(g.natDegree + h.natDegree) := by
    rw [show g * b = e - a * h by rw [← eq, add_sub_cancel_left]]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt he hh')
  by_cases h0 : b = 0
  · simp [h0]
  rw [degree_mul, degree_eq_natDegree hg.ne_zero, degree_eq_natDegree h0,
    ← Nat.cast_add, Nat.cast_lt, Nat.add_lt_add_iff_left] at hb
  rwa [degree_eq_natDegree h0, Nat.cast_lt]

private def assemble {R : Type*} [CommSemiring R] (d : ℕ) (f : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), monomial i (f i)

private theorem assemble_coeff {R : Type*} [CommSemiring R] (d : ℕ) (f : ℕ → R)
    (hf : ∀ i, d < i → f i = 0) (i : ℕ) : (assemble d f).coeff i = f i := by
  simp only [assemble, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp only [Finset.mem_range]
    intro hi
    simp [hf i (by omega)]

private def slice (P : (PowerSeries L)[X]) (n : ℕ) : L[X] :=
  assemble P.natDegree fun i => PowerSeries.coeff n (P.coeff i)

private theorem slice_coeff (P : (PowerSeries L)[X]) (n i : ℕ) :
    (slice P n).coeff i = PowerSeries.coeff n (P.coeff i) :=
  assemble_coeff _ _ (fun j hj => by simp [coeff_eq_zero_of_natDegree_lt hj]) i

private theorem slice_zero (P : (PowerSeries L)[X]) :
    slice P 0 = P.map PowerSeries.constantCoeff := by
  ext
  simp [slice_coeff, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem slice_mul (G H : (PowerSeries L)[X]) (n : ℕ) :
    slice (G * H) n = ∑ p ∈ antidiagonal n, slice G p.1 * slice H p.2 := by
  ext i
  simp only [slice_coeff, Polynomial.coeff_mul, map_sum, PowerSeries.coeff_mul, finsetSum_coeff]
  exact Finset.sum_comm

private theorem assembleLift (g : L[X]) (hg : g.Monic) (f : ℕ → L[X])
    (hf : f 0 = g) (hd : ∀ n, 0 < n → (f n).degree < g.natDegree) :
    ∃ G : (PowerSeries L)[X], G.Monic ∧ G.natDegree = g.natDegree ∧ ∀ n, slice G n = f n := by
  let G := assemble g.natDegree fun i => PowerSeries.mk fun n => (f n).coeff i
  have hc (i : ℕ) : G.coeff i = PowerSeries.mk fun n => (f n).coeff i := by
    apply assemble_coeff
    intro j hj
    ext n
    rw [PowerSeries.coeff_mk, map_zero]
    cases n with
    | zero => rw [hf]; exact coeff_eq_zero_of_natDegree_lt hj
    | succ n => exact (degree_lt_iff_coeff_zero _ _).mp (hd _ (by omega)) j hj.le
  have ht : G.coeff g.natDegree = 1 := by
    ext n
    rw [hc, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp [hf, hg.coeff_natDegree]
    | succ n =>
      rw [if_neg (by omega)]
      exact (degree_lt_iff_coeff_zero _ _).mp (hd _ (by omega)) _ le_rfl
  have le : G.natDegree ≤ g.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext n
    rw [hc, PowerSeries.coeff_mk, map_zero]
    cases n with
    | zero => rw [hf]; exact coeff_eq_zero_of_natDegree_lt hi
    | succ n => exact (degree_lt_iff_coeff_zero _ _).mp (hd _ (by omega)) i hi.le
  refine ⟨G, monic_of_natDegree_le_of_coeff_eq_one _ le ht,
    le.antisymm (le_natDegree_of_ne_zero (ht ▸ one_ne_zero)), fun n => ?_⟩
  ext i
  rw [slice_coeff, hc, PowerSeries.coeff_mk]


private def middle (n : ℕ) :=
  ((antidiagonal n).erase (0,n)).erase (n,0)

private theorem inside {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ middle n) :
    0 < p.1 ∧ p.1 < n ∧ 0 < p.2 ∧ p.2 < n := by
  rcases p with ⟨i,j⟩
  simp [middle] at hp
  omega

private theorem recursion {A : Type*} [Inhabited A] (step : ℕ → (ℕ → A) → A)
    (hs : ∀ n f g, (∀ i < n, f i = g i) → step n f = step n g) :
    ∃ f, ∀ n, f n = step n f := by
  let f : ℕ → A := fun n => Nat.strongRecOn n fun k ih =>
    step k fun i => if h : i < k then ih i h else default
  refine ⟨f, fun n => ?_⟩
  conv_lhs => unfold f; rw [Nat.strongRecOn_eq]
  apply hs
  intro i hi
  rw [dif_pos hi]


/-- Lift a coprime monic factorization of the reduction modulo $t$, preserving degrees. -/
theorem hensel_factor (P : Polynomial (PowerSeries L)) (hP : P.Monic)
    (g₀ h₀ : Polynomial L) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hcop : IsCoprime g₀ h₀)
    (hred : P.map PowerSeries.constantCoeff = g₀ * h₀) :
    ∃ G H : Polynomial (PowerSeries L),
      G.Monic ∧ H.Monic ∧
      G.natDegree = g₀.natDegree ∧ H.natDegree = h₀.natDegree ∧
      G.map PowerSeries.constantCoeff = g₀ ∧ H.map PowerSeries.constantCoeff = h₀ ∧
      P = G * H := by
  classical
  have hd : P.natDegree = g₀.natDegree + h₀.natDegree := by
    rw [← hP.natDegree_map PowerSeries.constantCoeff, hred,
      natDegree_mul hg₀.ne_zero hh₀.ne_zero]
  have solve (e : L[X]) : ∃ z : L[X] × L[X], e.degree < ↑P.natDegree →
      z.1.degree < g₀.natDegree ∧ z.2.degree < h₀.natDegree ∧ z.1 * h₀ + g₀ * z.2 = e := by
    by_cases he : e.degree < ↑P.natDegree
    · obtain ⟨a,b,h⟩ := correct hg₀ hh₀ hcop (hd ▸ he)
      exact ⟨(a,b), fun _ => h⟩
    exact ⟨0, fun h => (he h).elim⟩
  choose fix hfix using solve
  let err (n : ℕ) (f : ℕ → L[X] × L[X]) :=
    slice P n - ∑ p ∈ middle n, (f p.1).1 * (f p.2).2
  obtain ⟨f,hf⟩ := recursion (A := L[X] × L[X])
    (fun n f => if n = 0 then (g₀,h₀) else fix (err n f)) (by
      intro n f g h
      have eq : err n f = err n g := by
        unfold err
        congr 1
        exact Finset.sum_congr rfl fun p hp => by
          rw [h _ (inside hp).2.1, h _ (inside hp).2.2.2]
      rw [eq])
  have hz : f 0 = (g₀,h₀) := by simpa using hf 0
  have spec (n : ℕ) (hn : 0 < n) :
      (f n).1.degree < g₀.natDegree ∧ (f n).2.degree < h₀.natDegree ∧
      (f n).1 * h₀ + g₀ * (f n).2 = err n f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [hf n, if_neg hn.ne']
      apply hfix
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      unfold err
      rw [coeff_sub, slice_coeff, finsetSum_coeff]
      have hp : PowerSeries.coeff n (P.coeff i) = 0 := by
        rcases hi.eq_or_lt with rfl | hi
        · rw [hP.coeff_natDegree, PowerSeries.coeff_one, if_neg hn.ne']
        rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]
      rw [hp, Finset.sum_eq_zero, sub_zero]
      intro p hp'
      obtain ⟨a,b,c,d⟩ := inside hp'
      apply (degree_lt_iff_coeff_zero _ _).mp _ i hi
      rw [degree_mul, hd, Nat.cast_add]
      exact lt_of_le_of_lt (add_le_add_right (ih _ d c).2.1.le _)
        (WithBot.add_lt_add_right (by simp) (ih _ b a).1)
  obtain ⟨G,hG,dG,sG⟩ := assembleLift g₀ hg₀ (fun n => (f n).1)
    (congrArg Prod.fst hz) (fun n hn => (spec n hn).1)
  obtain ⟨H,hH,dH,sH⟩ := assembleLift h₀ hh₀ (fun n => (f n).2)
    (congrArg Prod.snd hz) (fun n hn => (spec n hn).2.1)
  have rg : G.map PowerSeries.constantCoeff = g₀ := by rw [← slice_zero, sG, hz]
  have rh : H.map PowerSeries.constantCoeff = h₀ := by rw [← slice_zero, sH, hz]
  refine ⟨G,H,hG,hH,dG,dH,rg,rh,?_⟩
  have eq (n : ℕ) : slice P n = slice (G * H) n := by
    by_cases hn : n = 0
    · subst n
      rw [slice_zero, slice_zero, Polynomial.map_mul, rg, rh, hred]
    simp only [slice_mul, sG, sH]
    rw [← Finset.sum_erase_add _ _ (show (0,n) ∈ antidiagonal n by simp),
      ← Finset.sum_erase_add _ _ (show (n,0) ∈ (antidiagonal n).erase (0,n) by simp [hn]), hz]
    have he := (spec n (Nat.pos_of_ne_zero hn)).2.2
    unfold err middle at he
    rw [add_assoc, he, add_sub_cancel]
  ext i n
  simpa only [slice_coeff] using congrArg (fun q : L[X] => q.coeff i) (eq n)


private theorem shift [CharZero L] (P : L[X]) (hp : P.Monic) (hd : 1 ≤ P.natDegree) :
    ∃ c : L, (taylor c P).coeff (P.natDegree - 1) = 0 := by
  let k := P.natDegree - 1
  have hk : 1 + k = P.natDegree := by unfold k; omega
  have hl : (hasseDeriv k P).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le P k) (by omega)
  have hc : (hasseDeriv k P).coeff 1 = (P.natDegree : L) := by
    rw [hasseDeriv_coeff, hk, hp.coeff_natDegree, mul_one]
    congr 1
    unfold k
    rw [Nat.choose_symm hd, Nat.choose_one_right]
  let a := (hasseDeriv k P).coeff 0
  have hn : (P.natDegree : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨-(a / P.natDegree), ?_⟩
  rw [taylor_coeff, eval_eq_sum_range' hl, Finset.sum_range_succ, Finset.sum_range_one,
    hc, pow_one, pow_zero, mul_one, mul_neg, mul_div_cancel₀ _ hn, add_neg_cancel]

private theorem smaller [CharZero L] [IsAlgClosed L] (p : L[X]) (hp : p.Monic)
    (hz : p.coeff (p.natDegree - 1) = 0)
    (r : ℕ) (hr : r < p.natDegree) (hn : p.coeff r ≠ 0) :
    ∃ g h : L[X], g.Monic ∧ h.Monic ∧ IsCoprime g h ∧ p = g * h ∧
      1 ≤ g.natDegree ∧ g.natDegree < p.natDegree := by
  have hd : 0 < p.natDegree := by omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree hp.ne_zero]; exact ne_of_gt (by exact_mod_cast hd))
  obtain ⟨h,he,hnx⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero x
  let g := (X - C x) ^ p.rootMultiplicity x
  have hg : g.Monic := (monic_X_sub_C x).pow _
  have dg : g.natDegree = p.rootMultiplicity x := by simp [g, natDegree_pow]
  have hh := hg.of_mul_monic_left (he ▸ hp : (g * h).Monic)
  have cop := ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hnx).pow_left
    (m := p.rootMultiplicity x)
  refine ⟨g,h,hg,hh,cop,he, dg.symm ▸ (rootMultiplicity_pos hp.ne_zero).mpr hx, ?_⟩
  have eq : p.natDegree = g.natDegree + h.natDegree :=
    (congrArg natDegree he).trans (natDegree_mul hg.ne_zero hh.ne_zero)
  by_contra! hle
  have hg' : p = g := by rw [he, hh.natDegree_eq_zero.mp (by omega), mul_one]
  have hc : p.nextCoeff = 0 := (nextCoeff_of_natDegree_pos hd).trans hz
  rw [hg'] at hc
  unfold g at hc
  rw [ (monic_X_sub_C x).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hc
  have hm : (↑(p.rootMultiplicity x) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((rootMultiplicity_pos hp.ne_zero).mpr hx).ne'
  have hx0 := neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hm)
  have hr' : r ≠ p.rootMultiplicity x := by omega
  apply hn
  rw [hg']
  subst x
  simp [g, coeff_X_pow, hr']

private theorem integralSeries (f : LaurentSeries L) (hf : 0 ≤ f.order) :
    f ∈ Set.range (PowerSeries.toLaurent (L := L)) := by
  refine ⟨PowerSeries.mk fun i => f.coeff i, ?_⟩
  ext i
  rw [PowerSeries.toLaurent, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  split
  · rename_i h
    exact (HahnSeries.coeff_eq_zero_of_lt_order (h.trans_le hf)).symm
  · rename_i h
    rw [← Int.eq_natAbs_of_nonneg (le_of_not_gt h)]

private theorem lowerFactor [CharZero L] [IsAlgClosed L] (P : (LaurentSeries L)[X])
    (hp : P.Monic) (hz : P.coeff (P.natDegree - 1) = 0)
    (hi : ∀ i, 0 ≤ (P.coeff i).order) (r : ℕ) (hr : r < P.natDegree)
    (hn : P.coeff r ≠ 0) (ho : (P.coeff r).order = 0) :
    ∃ G : (LaurentSeries L)[X], G.Monic ∧ G ∣ P ∧ 1 ≤ G.natDegree ∧
      G.natDegree < P.natDegree := by
  obtain ⟨Q,hQ⟩ := (lifts_iff_set_range P).mp ((lifts_iff_coeff_lifts P).mpr
    (fun i => integralSeries _ (hi i)))
  have hq : Q.Monic := monic_of_injective HahnSeries.ofPowerSeries_injective (hQ.symm ▸ hp)
  let p := Q.map PowerSeries.constantCoeff
  have dp : p.natDegree = P.natDegree := by
    rw [← hQ, hq.natDegree_map, hq.natDegree_map]
  have hc (i : ℕ) : p.coeff i = (P.coeff i).coeff 0 := by
    rw [← hQ, coeff_map, coeff_map, PowerSeries.toLaurent, PowerSeries.coeff_coe]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hz' : p.coeff (p.natDegree - 1) = 0 := by rw [dp, hc, hz]; rfl
  have hn' : p.coeff r ≠ 0 := by
    rw [hc, ← ho, ne_eq, HahnSeries.coeff_order_eq_zero]
    exact hn
  obtain ⟨g,h,hg,hh,cop,he,lo,lt⟩ := smaller p (hq.map _) hz' r (dp.symm ▸ hr) hn'
  obtain ⟨G,H,hG,_,dG,_,_,_,e⟩ := hensel_factor Q hq g h hg hh cop he
  refine ⟨G.map PowerSeries.toLaurent,hG.map _,?_,?_⟩
  · rw [← hQ,e,Polynomial.map_mul]
    exact dvd_mul_right _ _
  · rw [hG.natDegree_map,dG,← dp]
    exact ⟨lo,lt⟩


/-- Choose the least slope ratio and scale so a lower coefficient survives reduction. -/
private theorem normalize [CharZero L] [IsAlgClosed L] (P : (LaurentSeries L)[X])
    (hp : P.Monic) (hd : 1 ≤ P.natDegree) (hz : P.coeff (P.natDegree - 1) = 0)
    (h0 : P.coeff 0 ≠ 0) :
    ∃ (b : ℕ) (hb : 0 < b) (s : LaurentSeries L) (G : (LaurentSeries L)[X]),
      s ≠ 0 ∧ G.Monic ∧ G ∣ (P.map (ramifyLS b hb)).scaleRoots s ∧
      1 ≤ G.natDegree ∧ G.natDegree < P.natDegree := by
  classical
  let S := (Finset.range P.natDegree).filter fun i => P.coeff i ≠ 0
  obtain ⟨r, hr, hmin⟩ := S.exists_min_image
    (fun i => ((P.coeff i).order : ℚ) / ((P.natDegree - i : ℕ) : ℚ))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, h0⟩⟩
  obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hr
  have lt := Finset.mem_range.mp hr
  let b := P.natDegree - r
  have hb : 0 < b := Nat.sub_pos_of_lt lt
  let a := (P.coeff r).order
  let s : LaurentSeries L := HahnSeries.single (-a) 1
  have hs : s ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let F := ramifyLS (L := L) b hb
  let Q := (P.map F).scaleRoots s
  have hq : Q.Monic := (monic_scaleRoots_iff _).mpr (hp.map _)
  have dq : Q.natDegree = P.natDegree :=
    (natDegree_scaleRoots _ _).trans (hp.natDegree_map _)
  have hc (i : ℕ) : Q.coeff i = F (P.coeff i) * s ^ (P.natDegree - i) := by
    rw [show Q = (P.map F).scaleRoots s from rfl, coeff_scaleRoots, coeff_map, hp.natDegree_map]
  have ord (i : ℕ) (hi : P.coeff i ≠ 0) :
      (Q.coeff i).order = b * (P.coeff i).order + ↑(P.natDegree - i) * (-a) := by
    rw [hc, HahnSeries.order_mul ((map_ne_zero F).mpr hi) (pow_ne_zero _ hs),
      HahnSeries.order_pow, show s.order = -a from HahnSeries.order_single one_ne_zero,
      nsmul_eq_mul]
    exact congrArg (· + _) (stretchOrder b hb _ hi)
  have hi (i : ℕ) : 0 ≤ (Q.coeff i).order := by
    rcases lt_trichotomy i P.natDegree with h|h|h
    · by_cases he : P.coeff i = 0
      · simp [hc, he]
      have hm := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, he⟩)
      have cmp := (div_le_div_iff₀ (show (0 : ℚ) < b by exact_mod_cast hb)
        (show (0 : ℚ) < ((P.natDegree - i : ℕ) : ℚ) by exact_mod_cast Nat.sub_pos_of_lt h)).mp hm
      rw [ord i he, mul_neg, ← sub_eq_add_neg, sub_nonneg, mul_comm, mul_comm (b : ℤ)]
      exact_mod_cast cmp
    · rw [h, ← dq, hq.coeff_natDegree]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (dq.symm ▸ h : Q.natDegree < i)]; simp
  have hz' : Q.coeff (Q.natDegree - 1) = 0 := by rw [dq, hc, hz, map_zero, zero_mul]
  have hn' : Q.coeff r ≠ 0 := by rw [hc]; exact mul_ne_zero ((map_ne_zero F).mpr hn) (pow_ne_zero _ hs)
  have ho : (Q.coeff r).order = 0 := by rw [ord r hn, mul_neg]; exact add_neg_cancel _
  obtain ⟨G,hG,dvd,lo,up⟩ := lowerFactor Q hq hz' hi r (dq.symm ▸ lt) hn' ho
  exact ⟨b,hb,s,G,hs,hG,dvd,lo,up.trans_eq dq⟩

/-- A monic polynomial of positive degree has a Laurent root after finite ramification. -/
theorem exists_root_laurent [IsAlgClosed L] [CharZero L]
    (P : Polynomial (LaurentSeries L)) (hP : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    ∃ (N : ℕ) (hN : 0 < N) (ζ : LaurentSeries L),
      (P.map (ramifyLS N hN)).eval ζ = 0 := by
  let : CharZero (LaurentSeries L) := by
    constructor
    intro m n h
    apply Nat.cast_injective (R := L)
    apply (algebraMap L (LaurentSeries L)).injective
    simpa using h
  induction d : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    obtain ⟨c,hc⟩ := shift P hP hdeg
    let Q := taylor c P
    have dq : Q.natDegree = P.natDegree := natDegree_taylor _ _
    have hq : Q.Monic := (leadingCoeff_taylor c P).trans hP
    suffices ∃ (N : ℕ) (hN : 0 < N) (z : LaurentSeries L), (Q.map (ramifyLS N hN)).eval z = 0 by
      obtain ⟨N,hN,z,hz⟩ := this
      unfold Q at hz
      rw [map_taylor, taylor_eval] at hz
      exact ⟨N,hN,_,hz⟩
    by_cases h0 : Q.coeff 0 = 0
    · refine ⟨1,one_pos,0,?_⟩
      rw [← coeff_zero_eq_eval_zero, coeff_map, h0, map_zero]
    obtain ⟨b,hb,s,G,hs,hG,⟨H,e⟩,lo,up⟩ := normalize Q hq (dq.symm ▸ hdeg)
      (by rw [dq]; exact hc) h0
    obtain ⟨M,hM,z,hz⟩ := ih G.natDegree (up.trans_eq (dq.trans d)) G hG lo rfl
    let F := ramifyLS (L := L) M hM
    have hn := (map_ne_zero F).mpr hs
    refine ⟨M*b, Nat.mul_pos hM hb,z / F s,?_⟩
    have h : (((Q.map (ramifyLS b hb)).scaleRoots s).map F).eval z = 0 := by
      rw [e, Polynomial.map_mul, eval_mul, show (G.map F).eval z = 0 from hz, zero_mul]
    have he : F.comp (ramifyLS b hb) = ramifyLS (M*b) (Nat.mul_pos hM hb) :=
      RingHom.ext fun f => ramifyLS_comp M b hM hb f
    rw [map_scaleRoots _ _ _ (by rw [(hq.map _).leadingCoeff, map_one]; exact one_ne_zero),
      Polynomial.map_map, he] at h
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero (Q.map (ramifyLS (M*b)
      (Nat.mul_pos hM hb))).natDegree hn)
    rw [← scaleRoots_eval_mul, mul_div_cancel₀ _ hn]
    exact h


private theorem psRoot [IsAlgClosed L] [CharZero L] (W : (PowerSeries L)[X])
    (hw : W.Monic) (hd : 1 ≤ W.natDegree) :
    ∃ (N : ℕ) (hN : 0 < N) (r : PowerSeries L), (W.map (ramifyPS N hN)).eval r = 0 := by
  obtain ⟨N,hN,z,hz⟩ := exists_root_laurent (W.map PowerSeries.toLaurent)
    (hw.map _) (by rwa [hw.natDegree_map])
  let A := W.map (ramifyPS N hN)
  have he : (A.map PowerSeries.toLaurent).eval z = 0 := by
    have eq : (ramifyLS (L := L) N hN).comp PowerSeries.toLaurent =
        PowerSeries.toLaurent.comp (ramifyPS N hN) :=
      RingHom.ext (ramifyLS_toLaurent N hN)
    rw [Polynomial.map_map, eq, ← Polynomial.map_map] at hz
    exact hz
  have hi : IsIntegral (PowerSeries L) z := by
    refine ⟨A,hw.map _,?_⟩
    rw [eval₂_eq_eval_map]
    exact he
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨N,hN,r,?_⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change PowerSeries.toLaurent (A.eval r) = PowerSeries.toLaurent 0
  rw [← eval_map_apply, show PowerSeries.toLaurent r = z from hr, he, map_zero]

private theorem splitAux [IsAlgClosed L] [CharZero L] (d : ℕ)
    (W : (PowerSeries L)[X]) (hw : W.Monic) (hd : W.natDegree = d)
    (hv : W.map PowerSeries.constantCoeff = X ^ d) :
    ∃ (N : ℕ) (hN : 0 < N) (roots : Fin d → PowerSeries L),
      (∀ i, PowerSeries.constantCoeff (roots i) = 0) ∧
      W.map (ramifyPS N hN) = ∏ i : Fin d, (X - C (roots i)) := by
  induction d generalizing W with
  | zero =>
    refine ⟨1,one_pos,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    simp [hw.natDegree_eq_zero.mp hd]
  | succ d ih =>
    obtain ⟨N,hN,r,hr⟩ := psRoot W hw (by omega)
    let A := W.map (ramifyPS N hN)
    have ha : A.Monic := hw.map _
    have red : A.map PowerSeries.constantCoeff = X ^ (d+1) := by
      unfold A
      rw [Polynomial.map_map, show (PowerSeries.constantCoeff (R := L)).comp
        (ramifyPS N hN) = PowerSeries.constantCoeff from
          RingHom.ext (constantCoeff_ramifyPS N hN), hv]
    have hzero : PowerSeries.constantCoeff r = 0 := by
      have h := eval_map_apply (p := A) PowerSeries.constantCoeff r
      rw [red, eval_pow, eval_X, show A.eval r = 0 from hr, map_zero] at h
      exact eq_zero_of_pow_eq_zero h
    obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show A.IsRoot r from hr)
    have hb := (monic_X_sub_C r).of_mul_monic_left (hB ▸ ha : ((X - C r) * B).Monic)
    have db : B.natDegree = d := by
      have da : A.natDegree = d+1 := (hw.natDegree_map _).trans hd
      rw [hB, natDegree_mul (X_sub_C_ne_zero _) hb.ne_zero, natDegree_X_sub_C] at da
      omega
    have rb : B.map PowerSeries.constantCoeff = X ^ d := by
      rw [hB, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hzero, map_zero,
        sub_zero, pow_succ'] at red
      exact mul_left_cancel₀ X_ne_zero red
    obtain ⟨M,hM,f,hf,ef⟩ := ih B hb db rb
    let F := ramifyPS (L := L) M hM
    refine ⟨M*N,Nat.mul_pos hM hN,Fin.cons (F r) f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [F,constantCoeff_ramifyPS] using hzero
      | succ i => simpa using hf i
    · rw [show ramifyPS (L := L) (M*N) (Nat.mul_pos hM hN) =
          F.comp (ramifyPS N hN) from (RingHom.ext (ramifyPS_comp M N hM hN)).symm,
        ← Polynomial.map_map, show W.map (ramifyPS N hN) = _ from hB,
        Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Fin.prod_univ_succ]
      simp [F, ef]

/-- After finite ramification a distinguished polynomial splits into linear factors
whose roots have zero constant coefficient. -/
theorem exists_splits_weierstrass_ps [IsAlgClosed L] [CharZero L]
    (W : Polynomial (PowerSeries L)) (hW : W.Monic)
    (hvan : ∀ r < W.natDegree, PowerSeries.constantCoeff (W.coeff r) = 0) :
    ∃ (N : ℕ) (hN : 0 < N) (roots : Fin W.natDegree → PowerSeries L),
      (∀ i, PowerSeries.constantCoeff (roots i) = 0) ∧
      W.map (ramifyPS N hN) = ∏ i : Fin W.natDegree, (X - C (roots i)) := by
  apply splitAux _ W hW rfl
  ext i
  rw [coeff_map, coeff_X_pow]
  rcases lt_trichotomy i W.natDegree with h|h|h
  · rw [hvan i h, if_neg h.ne]
  · rw [h, hW.coeff_natDegree, map_one, if_pos rfl]
  · rw [coeff_eq_zero_of_natDegree_lt h, map_zero, if_neg h.ne']


section
open HahnSeries

private theorem rawCoeff (f : LaurentSeries L) (n : ℤ) :
    (LaurentSeries.derivative L f).coeff n = ((n + 1 : ℤ) : L) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one, zsmul_eq_mul]

private def euler (f : LaurentSeries L) : LaurentSeries L :=
  single 1 1 * LaurentSeries.derivative L f

private theorem eulerCoeff (f : LaurentSeries L) (n : ℤ) :
    (euler f).coeff n = n * f.coeff n := by
  rw [euler, coeff_single_mul, one_mul, rawCoeff, sub_add_cancel]

private theorem eulerSupport (f : LaurentSeries L) : (euler f).support ⊆ f.support := by
  intro i hi
  rw [mem_support, eulerCoeff] at hi
  exact (mem_support _ _).mpr (right_ne_zero_of_mul hi)

private theorem eulerMul (f g : LaurentSeries L) :
    euler (f * g) = f * euler g + euler f * g := by
  ext i
  rw [eulerCoeff, HahnSeries.coeff_mul, Finset.mul_sum, HahnSeries.coeff_add,
    coeff_mul_right' g.isPWO_support (eulerSupport g),
    coeff_mul_left' f.isPWO_support (eulerSupport f), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [eulerCoeff, eulerCoeff, ← (Finset.mem_antidiagonal.mp hp).2.2, Int.cast_add]
  ring

/-- Formal differentiation with respect to the Laurent parameter. -/
def laurentDeriv : Derivation L (LaurentSeries L) (LaurentSeries L) where
  toLinearMap := by
    refine @LinearMap.mk L L _ _ (RingHom.id L) (LaurentSeries L) (LaurentSeries L)
      _ _ Algebra.toModule _ ⟨fun f => LaurentSeries.derivative L f, fun f g => map_add _ f g⟩ ?_
    intro c f
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      PowerSeries.coe_C]
    ext i
    change (LaurentSeries.derivative L (HahnSeries.C c * f)).coeff i =
      (c • LaurentSeries.derivative L f).coeff i
    rw [rawCoeff, HahnSeries.C_apply, coeff_single_mul, sub_zero,
      HahnSeries.coeff_smul, rawCoeff, smul_eq_mul]
    ring
  map_one_eq_zero' := by
    change LaurentSeries.derivative L (1 : LaurentSeries L) = 0
    ext i
    rw [rawCoeff, HahnSeries.coeff_one]
    split <;> simp_all
  leibniz' f g := by
    change LaurentSeries.derivative L (f * g) =
      f * LaurentSeries.derivative L g + g * LaurentSeries.derivative L f
    apply mul_left_cancel₀ (HahnSeries.single_ne_zero (a := (1 : ℤ)) (one_ne_zero : (1 : L) ≠ 0))
    rw [show single 1 (1 : L) * LaurentSeries.derivative L (f * g) = _ from eulerMul f g]
    unfold euler
    ring

theorem formal_laurent_deriv (f : LaurentSeries L) (n : ℤ) :
    (laurentDeriv f).coeff n = ((n + 1 : ℤ) : L) * f.coeff (n + 1) :=
  rawCoeff f n

theorem laurentDeriv_coeff_neg_one (f : LaurentSeries L) :
    (laurentDeriv f).coeff (-1) = 0 := by
  simp [formal_laurent_deriv]

theorem laurentDeriv_log_coeff_neg_one (g : LaurentSeries L) (hg : g ≠ 0) :
    (laurentDeriv g / g).coeff (-1) = (g.order : L) := by
  have ho : g.order + g⁻¹.order = 0 := by
    rw [← HahnSeries.order_mul hg (inv_ne_zero hg), mul_inv_cancel₀ hg, order_one]
  have h : (euler g * g⁻¹).coeff 0 = (g.order : L) * (g * g⁻¹).coeff 0 := by
    rw [coeff_mul_left' g.isPWO_support (eulerSupport g), HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hi,hj,he⟩ := Finset.mem_antidiagonal.mp hp
    have le := order_le_of_coeff_ne_zero ((mem_support _ _).mp hi)
    have le' := order_le_of_coeff_ne_zero ((mem_support _ _).mp hj)
    rw [eulerCoeff, show p.1 = g.order by omega, mul_assoc]
  rw [euler, mul_assoc, coeff_single_mul, zero_sub, one_mul, mul_inv_cancel₀ hg,
    HahnSeries.coeff_one, if_pos rfl, mul_one] at h
  rw [div_eq_mul_inv]
  exact h

theorem residue_eq_zero_of_deriv (f : LaurentSeries L) :
    (laurentDeriv f).coeff (-1) = 0 := laurentDeriv_coeff_neg_one f

theorem residue_log_deriv (g : LaurentSeries L) (hg : g ≠ 0) :
    (laurentDeriv g / g).coeff (-1) = (g.order : L) := laurentDeriv_log_coeff_neg_one g hg

theorem laurentDeriv_toLaurent (f : PowerSeries L) :
    laurentDeriv (PowerSeries.toLaurent f) =
      PowerSeries.toLaurent (PowerSeries.derivative L f) := by
  ext i
  rw [formal_laurent_deriv, PowerSeries.toLaurent, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [if_pos hi]
    rcases lt_or_eq_of_le (show i + 1 ≤ 0 by omega) with h|h
    · rw [if_pos h, mul_zero]
    · rw [h, Int.cast_zero, zero_mul]
  · lift i to ℕ using le_of_not_gt hi
    simp [PowerSeries.coeff_derivative, mul_comm, Int.natAbs_add_of_nonneg, hi,
      show ¬ (i : ℤ) + 1 < 0 by omega]

end
end
end MO440308.Puiseux



/-! Convergent series, exponential substitution, one-dimensional curve selection
and elimination by polynomial resultants. -/

namespace MO440308.Weierstrass
noncomputable section

variable {p : ℕ}

def ConvergesOn (F : MvPowerSeries (Fin p) ℂ) (r : ℝ) : Prop :=
  0 < r ∧ Summable (fun α : Fin p →₀ ℕ =>
    ‖MvPowerSeries.coeff α F‖ * r ^ (α.sum fun _ k => k))

def evalPS (F : MvPowerSeries (Fin p) ℂ) (x : Fin p → ℂ) : ℂ :=
  ∑' α : Fin p →₀ ℕ, MvPowerSeries.coeff α F * ∏ i : Fin p, x i ^ (α i)

def expLinearPS (u : Fin p → ℂ) : MvPowerSeries (Fin p) ℂ :=
  fun α => ∏ i : Fin p, u i ^ (α i) / ((α i).factorial : ℂ)

private theorem mulSum {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun a : ι × κ => f a.1 * g a.2) (x * y) :=
  hf.mul hg (hf.summable.norm.mul_norm hg.summable.norm).of_norm

private theorem expProduct (v : Fin p → ℂ) :
    HasSum (fun a : Fin p → ℕ => ∏ i, v i ^ a i / (a i).factorial)
      (∏ i, Complex.exp (v i)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (p+1) => ℕ)).hasSum_iff, Fin.prod_univ_succ]
    have h : HasSum (fun n : ℕ => v 0 ^ n / n.factorial) (Complex.exp (v 0)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have t := ih (fun i => v i.succ)
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv, div_mul_div_comm] using
      mulSum h t

private theorem expSum (u x : Fin p → ℂ) :
    HasSum (fun a : Fin p →₀ ℕ =>
      MvPowerSeries.coeff a (expLinearPS u) * ∏ i, x i ^ a i)
      (Complex.exp (∑ i, u i * x i)) := by
  rw [Complex.exp_sum]
  convert (Finsupp.equivFunOnFinite.hasSum_iff.mpr (expProduct (fun i => u i * x i))) using 1
  funext a
  simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply, expLinearPS,
    MvPowerSeries.coeff_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _; rw [mul_pow, div_mul_eq_mul_div]

theorem evalPS_expLinearPS (u x : Fin p → ℂ) :
    evalPS (expLinearPS u) x = Complex.exp (∑ i, u i * x i) :=
  (expSum u x).tsum_eq

theorem convergesOn_expLinearPS (u : Fin p → ℂ) (r : ℝ) (hr : 0 < r) :
    ConvergesOn (expLinearPS u) r := by
  refine ⟨hr, (expSum u (fun _ => (r : ℂ))).summable.norm.congr fun a => ?_⟩
  rw [norm_mul, norm_prod, Finsupp.sum_fintype _ _ (by simp), ← Finset.prod_pow_eq_pow_sum]
  simp [norm_pow, abs_of_pos hr]

private theorem groupDegree (f : (Fin p →₀ ℕ) → ℂ) (hf : Function.HasFiniteSupport f) :
    ∑ᶠ a, f a = ∑ᶠ n : ℕ, ∑ k ∈ Finset.univ.piAntidiag n,
      f (Finsupp.equivFunOnFinite.symm k) := by
  classical
  let e : (Fin p → ℕ) ≃ (Fin p →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let s := (hf.preimage e.injective.injOn).toFinset
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_support_subset _ (s := s)
    (by intro a ha; exact (Set.Finite.mem_toFinset _).mpr ha),
    ← finsum_sum_filter (fun a : Fin p → ℕ => ∑ i, a i)]
  apply finsum_congr
  intro n
  apply Finset.sum_subset
  · intro a ha
    exact Finset.mem_piAntidiag.mpr ⟨(Finset.mem_filter.mp ha).2, by simp⟩
  · intro a ha h
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hn,
      (Finset.mem_piAntidiag.mp ha).1⟩)

private theorem factorialWeight (a : Fin p → ℕ) (n : ℕ) (ha : ∑ i, a i = n) :
    (n.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ a : ℂ) =
      (∏ i, ((a i).factorial : ℂ))⁻¹ := by
  subst n
  have h : (∏ i, ((a i).factorial : ℂ)) * (Nat.multinomial Finset.univ a : ℂ) =
      ((∑ i, a i).factorial : ℂ) := by exact_mod_cast Nat.multinomial_spec Finset.univ a
  have h₁ : (∏ i, ((a i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _
  have h₂ : ((∑ i, a i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  first | exact h | rw [mul_comm]; exact h

theorem subst_expLinearPS (u : Fin p → ℂ) (η : Fin p → PowerSeries ℂ)
    (hη : ∀ i, PowerSeries.constantCoeff (η i) = 0) :
    MvPowerSeries.subst η (expLinearPS u) =
      PowerSeries.subst (∑ i, PowerSeries.C (u i) * η i)
        (PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹) := by
  have he : MvPowerSeries.HasSubst η := MvPowerSeries.hasSubst_of_constantCoeff_zero hη
  have hs : PowerSeries.HasSubst (∑ i, PowerSeries.C (u i) * η i) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hη])
  apply MvPowerSeries.ext
  intro b
  rw [MvPowerSeries.coeff_subst he, PowerSeries.coeff_subst hs,
    groupDegree _ (MvPowerSeries.coeff_subst_finite he _ b)]
  apply finsum_congr
  intro n
  rw [PowerSeries.coeff_mk, Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finsupp.prod_fintype _ _ (by simp)]
  change (∏ i, u i ^ a i / ((a i).factorial : ℂ)) •
    MvPowerSeries.coeff b (∏ i, η i ^ a i) = _
  simp only [mul_pow, ← map_pow, Finset.prod_mul_distrib, ← map_prod, Finset.prod_div_distrib]
  rw [← map_natCast (PowerSeries.C (R := ℂ)), ← mul_assoc, ← map_mul]
  rw [show PowerSeries.C = (MvPowerSeries.C (σ := Unit) (R := ℂ)) from rfl,
    MvPowerSeries.coeff_C_mul, smul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, factorialWeight a n (Finset.mem_piAntidiag.mp ha).1]
  ring

open Filter Topology

theorem ConvergesOn.tendsto_evalPS {F : MvPowerSeries (Fin p) ℂ} {r : ℝ}
    (hf : ConvergesOn F r) {a : ℕ → Fin p → ℂ} {x : Fin p → ℂ}
    (hb : ∀ k i, ‖a k i‖ < r) (ht : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun k => evalPS F (a k)) atTop (𝓝 (evalPS F x)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun k b => MvPowerSeries.coeff b F * ∏ i, a k i ^ b i) hf.2
    (fun b => tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ =>
      (tendsto_pi_nhds.mp ht i).pow _)) ?_
  refine Eventually.of_forall fun k b => ?_
  rw [norm_mul, norm_prod, Finsupp.sum_fintype _ _ (by simp), ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb k i).le _

private theorem coeff_zero_of_accumulation (c : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (hc : Summable (fun n => ‖c n‖ * r ^ n)) (x : ℕ → ℂ)
    (hx : Tendsto x atTop (𝓝 0)) (hne : ∀ k, x k ≠ 0)
    (hb : ∀ k, ‖x k‖ < r) (hz : ∀ k, ∑' n, c n * x k ^ n = 0) :
    ∀ d, c d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let f (z : ℂ) (n : ℕ) := c n * z ^ (n - d)
    have ht : Tendsto (fun k => ∑' n, f (x k) n) atTop (𝓝 (∑' n, f 0 n)) := by
      refine tendsto_tsum_of_dominated_convergence (f := fun k => f (x k))
        (hc.div_const (r ^ d)) (fun n => tendsto_const_nhds.mul (hx.pow _)) ?_
      refine Eventually.of_forall fun k n => ?_
      by_cases h : n < d
      · simp [f, ih n h]
      rw [show ‖c n‖ * r ^ n / r ^ d = ‖c n‖ * r ^ (n - d) by
        rw [mul_div_assoc, pow_sub₀ _ (ne_of_gt hr) (le_of_not_gt h), div_eq_mul_inv]]
      simp only [f, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb k).le _) (norm_nonneg _)
    have he (k : ℕ) : ∑' n, f (x k) n = 0 := by
      apply mul_right_cancel₀ (pow_ne_zero d (hne k))
      rw [zero_mul, ← tsum_mul_right, ← hz k]
      apply tsum_congr
      intro n
      by_cases h : n < d
      · simp [f, ih n h]
      simp only [f, mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_not_gt h)]
    have hl := tendsto_nhds_unique ht (show Tendsto (fun k => ∑' n, f (x k) n) atTop (𝓝 0)
      from tendsto_const_nhds.congr (fun k => (he k).symm))
    rw [tsum_eq_single d] at hl
    · simpa [f] using hl
    · intro n hn
      rcases lt_or_gt_of_ne hn with h|h
      · simp [f, ih n h]
      · simp [f, zero_pow (Nat.sub_pos_of_lt h).ne']

theorem zero_of_accPt_one (F : MvPowerSeries (Fin 1) ℂ) {r : ℝ} (hf : ConvergesOn F r)
    (a : ℕ → Fin 1 → ℂ) (ha : ∀ k, a k ≠ 0) (hb : ∀ k i, ‖a k i‖ < r)
    (ht : Tendsto a atTop (𝓝 0)) (hz : ∀ k, evalPS F (a k) = 0) : F = 0 := by
  let e : ℕ ≃ (Fin 1 →₀ ℕ) := (Finsupp.uniqueEquiv 0).symm
  have hc : Summable (fun n => ‖MvPowerSeries.coeff (e n) F‖ * r ^ n) := by
    simpa [Function.comp_def, e] using e.summable_iff.mpr hf.2
  have hn (k : ℕ) : a k 0 ≠ 0 := by
    intro h
    exact ha k (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have he := coeff_zero_of_accumulation (fun n => MvPowerSeries.coeff (e n) F) hf.1 hc
    (fun k => a k 0) (tendsto_pi_nhds.mp ht 0) hn (fun k => hb k 0) (by
      intro k
      specialize hz k
      rw [evalPS, ← e.tsum_eq] at hz
      simpa [e] using hz)
  ext b
  obtain ⟨n, rfl⟩ := e.surjective b
  rw [map_zero, he]

theorem exists_formal_curve_of_zero {m : ℕ} (hp : 0 < p)
    (F : Fin m → MvPowerSeries (Fin p) ℂ) (hf : ∀ j, F j = 0) :
    ∃ η : Fin p → PowerSeries ℂ,
      (∀ i, PowerSeries.constantCoeff (η i) = 0) ∧
      (∃ i, η i ≠ 0) ∧ (∀ j, MvPowerSeries.subst η (F j) = 0) := by
  refine ⟨fun _ => PowerSeries.X, fun _ => PowerSeries.constantCoeff_X,
    ⟨⟨0, hp⟩, PowerSeries.X_ne_zero⟩, fun j => ?_⟩
  have h : MvPowerSeries.HasSubst (fun _ : Fin p => (PowerSeries.X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => PowerSeries.constantCoeff_X)
  rw [hf, ← MvPowerSeries.coe_substAlgHom h, map_zero]

theorem exists_formal_curve_of_accPt_le_one (hp : p ≤ 1) (m : ℕ)
    (F : Fin m → MvPowerSeries (Fin p) ℂ) (r : ℝ)
    (hf : ∀ j, ConvergesOn (F j) r)
    (h : ∃ a : ℕ → (Fin p → ℂ),
      (∀ k, a k ≠ 0) ∧ (∀ k i, ‖a k i‖ < r) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ k j, evalPS (F j) (a k) = 0)) :
    ∃ η : Fin p → PowerSeries ℂ,
      (∀ i, PowerSeries.constantCoeff (η i) = 0) ∧
      (∃ i, η i ≠ 0) ∧ (∀ j, MvPowerSeries.subst η (F j) = 0) := by
  obtain ⟨a, ha, hb, ht, hz⟩ := h
  interval_cases p
  · exact (ha 0 (Subsingleton.elim _ _)).elim
  · exact exists_formal_curve_of_zero (by decide) F fun j =>
      zero_of_accPt_one _ (hf j) a ha hb ht (fun k => hz k j)

section Elimination
open Polynomial
variable {A : Type*} [CommRing A] {m : ℕ}

/-- Combine the equations with independent indeterminates. -/
def genericCombination (R : Fin m → Polynomial A) :
    Polynomial (MvPolynomial (Fin m) A) :=
  ∑ j, C (MvPolynomial.X j) * (R j).map MvPolynomial.C

/-- The support of an eliminant gives a finite family of equations before specialization. -/
theorem map_zero_iff_support_coeff {B : Type*} [CommRing B] (φ : A →+* B)
    (H : MvPolynomial (Fin m) A) :
    MvPolynomial.map φ H = 0 ↔
      ∀ a ∈ H.support, φ (MvPolynomial.coeff a H) = 0 := by
  constructor
  · intro h a _
    rw [← MvPolynomial.coeff_map, h, MvPolynomial.coeff_zero]
  · intro h
    ext a
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    by_cases ha : a ∈ H.support
    · exact h a ha
    · rw [not_iff_not.mpr MvPolynomial.mem_support_iff] at ha
      rw [not_ne_iff.mp ha, map_zero]

theorem map_eliminant {B : Type*} [CommRing B] (φ : A →+* B)
    (W : Polynomial A) (R : Fin m → Polynomial A) (d n : ℕ) :
    MvPolynomial.map φ ((W.map MvPolynomial.C).resultant (genericCombination R) d n) =
      ((W.map φ).map MvPolynomial.C).resultant
        (genericCombination (fun j => (R j).map φ)) d n := by
  have he : (MvPolynomial.map (σ := Fin m) φ).comp MvPolynomial.C =
      MvPolynomial.C.comp φ := by ext; simp
  rw [← resultant_map_map]
  unfold genericCombination
  rw [Polynomial.map_map, he, Polynomial.map_map, Polynomial.map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_X, Polynomial.map_map,
    he, Polynomial.map_map]

theorem resultant_zero_of_commonRoot (W : Polynomial A) (R : Fin m → Polynomial A)
    (z : A) (hw : W.eval z = 0) (hr : ∀ j, (R j).eval z = 0)
    (d n : ℕ) (hd : W.natDegree ≤ d) (hp : d ≠ 0)
    (hn : (genericCombination R).natDegree ≤ n) :
    (W.map MvPolynomial.C).resultant (genericCombination R) d n = 0 := by
  obtain ⟨a, b, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant
    (W.map MvPolynomial.C) (genericCombination R) (natDegree_map_le.trans hd) hn (.inl hp)
  have he := congrArg (eval (MvPolynomial.C z)) h
  simpa [eval_add, eval_mul, eval_map_apply, hw, genericCombination, eval_finsetSum, hr]
    using he.symm

variable [IsDomain A]

theorem commonRoot_of_resultant_zero (W : Polynomial A) (R : Fin m → Polynomial A)
    (z : Fin W.natDegree → A) (hs : W = ∏ i, (X - C (z i)))
    (n : ℕ) (hn : (genericCombination R).natDegree ≤ n)
    (h : (W.map MvPolynomial.C).resultant (genericCombination R)
      (W.map (MvPolynomial.C (σ := Fin m))).natDegree n = 0) :
    ∃ i, ∀ j, (R j).eval (z i) = 0 := by
  have he : W.map (MvPolynomial.C (σ := Fin m)) =
      ∏ i, (X - C (MvPolynomial.C (z i))) := by
    exact (congrArg (fun f : Polynomial A => f.map (MvPolynomial.C (σ := Fin m))) hs).trans
      (by simp [Polynomial.map_prod])
  rw [he, resultant_prod_left _ _ _ _ (by simp) hn] at h
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn] at hi
  refine ⟨i, fun j => ?_⟩
  simp only [genericCombination, eval_finsetSum, eval_mul, eval_C, eval_map_apply] at hi
  have hh := congrArg (MvPolynomial.eval (fun k => if k = j then (1 : A) else 0)) hi
  simpa using hh

end Elimination
end
end MO440308.Weierstrass


/-!
# Formal curve selection for convergent complex power series

Weighted absolute convergence gives division by a regular series. Preparation and
resultant elimination reduce the dimension. The lifting step uses the splitting
theorem in `Puiseux` and the resultant lemmas in `Weierstrass`.
-/
namespace MO440308.Weierstrass
noncomputable section
open Filter Topology Polynomial MO440308.Puiseux

variable {p m : ℕ}

def CurveSelection (p : ℕ) : Prop :=
  ∀ (m : ℕ) (F : Fin m → MvPowerSeries (Fin p) ℂ) (r : ℝ),
    (∀ j, ConvergesOn (F j) r) →
    (∃ a : ℕ → (Fin p → ℂ),
      (∀ k, a k ≠ 0) ∧ (∀ k i, ‖a k i‖ < r) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ k j, evalPS (F j) (a k) = 0)) →
    ∃ η : Fin p → PowerSeries ℂ,
      (∀ i, PowerSeries.constantCoeff (η i) = 0) ∧
      (∃ i, η i ≠ 0) ∧ (∀ j, MvPowerSeries.subst η (F j) = 0)

def eliminant {A : Type} [CommRing A] (W : Polynomial A) (R : Fin m → Polynomial A) :=
  (W.map MvPolynomial.C).resultant (genericCombination R) W.natDegree
    (genericCombination R).natDegree

private theorem combination_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (R : Fin m → Polynomial A) :
    genericCombination (fun j => (R j).map φ) =
      (genericCombination R).map (MvPolynomial.map φ) := by
  have he : (MvPolynomial.map (σ := Fin m) φ).comp MvPolynomial.C =
      MvPolynomial.C.comp φ := by ext; simp
  unfold genericCombination
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_X, Polynomial.map_map,
    Polynomial.map_map, he]

theorem eliminant_vanishes {A : Type} [CommRing A] (φ : A →+* ℂ)
    (W : Polynomial A) (R : Fin m → Polynomial A) (hd : W.natDegree ≠ 0)
    (z : ℂ) (hw : (W.map φ).eval z = 0) (hr : ∀ j, ((R j).map φ).eval z = 0) :
    MvPolynomial.map φ (eliminant W R) = 0 := by
  unfold eliminant
  rw [map_eliminant]
  exact resultant_zero_of_commonRoot _ _ z hw hr _ _ natDegree_map_le hd
    (by rw [combination_map]; exact natDegree_map_le)

theorem lift_eliminant {A : Type} [CommRing A] (φ : A →+* PowerSeries ℂ)
    (W : Polynomial A) (R : Fin m → Polynomial A) (hw : W.Monic)
    (hv : ∀ k < W.natDegree, PowerSeries.constantCoeff (φ (W.coeff k)) = 0)
    (he : MvPolynomial.map φ (eliminant W R) = 0) :
    ∃ (N : ℕ) (hN : 0 < N) (z : PowerSeries ℂ),
      PowerSeries.constantCoeff z = 0 ∧
      (W.map ((ramifyPS N hN).comp φ)).eval z = 0 ∧
      ∀ j, ((R j).map ((ramifyPS N hN).comp φ)).eval z = 0 := by
  obtain ⟨N, hN, roots, hc, hs⟩ := exists_splits_weierstrass_ps (W.map φ) (hw.map φ)
    (by rw [hw.natDegree_map]; intro k hk; rw [coeff_map]; exact hv k hk)
  let ψ := (ramifyPS (L := ℂ) N hN).comp φ
  rw [Polynomial.map_map] at hs
  have ht : MvPolynomial.map ψ (eliminant W R) = 0 := by
    rw [show ψ = (ramifyPS N hN).comp φ from rfl, ← MvPolynomial.map_map, he, map_zero]
  unfold eliminant at ht
  rw [map_eliminant] at ht
  have hd : (W.map ψ).natDegree = (W.map φ).natDegree := by rw [hw.natDegree_map, hw.natDegree_map]
  let e := finCongr hd
  have hprod : W.map ψ = ∏ i, (X - C (roots (e i))) :=
    hs.trans (Equiv.prod_comp e (fun i => X - C (roots i))).symm
  obtain ⟨i, hi⟩ := commonRoot_of_resultant_zero (W.map ψ) (fun j => (R j).map ψ)
    (roots ∘ e) hprod (genericCombination R).natDegree
    (by rw [combination_map]; exact natDegree_map_le)
    (by rw [(hw.map ψ).natDegree_map, hw.natDegree_map]; exact ht)
  refine ⟨N, hN, roots (e i), hc _, ?_, hi⟩
  change (W.map ψ).eval _ = _
  refine (congrArg (eval (roots (e i))) hprod).trans ?_
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

section Norm
open MvPowerSeries Finset.HasAntidiagonal

private theorem convolution {K : Type} [NormedField K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
    {I : Type} [AddCommMonoid I] [Finset.HasAntidiagonal I]
    {f g : I → K} (hf : Summable f) (hg : Summable g) :
    HasSum (fun a => ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a, f b.1 * g b.2)
      ((∑' a, f a) * ∑' a, g a) := by
  have h := (hf.hasSum.mul hg.hasSum (hf.norm.mul_norm hg.norm).of_norm).tsum_fiberwise
    (fun b : I × I => b.1 + b.2)
  refine h.congr_fun ?_
  intro a
  rw [tsum_subtype _ (fun b : I × I => f b.1 * g b.2), tsum_eq_sum (s := Finset.HasAntidiagonal.antidiagonal a)]
  · apply Finset.sum_congr rfl
    intro b hb
    exact (Set.indicator_of_mem (show b ∈ (fun b : I × I => b.1 + b.2) ⁻¹' ({a} : Set I)
      from Finset.HasAntidiagonal.mem_antidiagonal.mp hb) (fun b : I × I => f b.1 * g b.2)).symm
  · intro b hb
    apply Set.indicator_of_notMem
    exact fun h => hb (Finset.HasAntidiagonal.mem_antidiagonal.mpr h)

def mass (ρ : Fin p → ℝ) (F : MvPowerSeries (Fin p) ℂ) (a : Fin p →₀ ℕ) :=
  ‖MvPowerSeries.coeff a F‖ * ∏ i, ρ i ^ a i

private theorem mass_mul (ρ : Fin p → ℝ) (hp : ∀ i, 0 < ρ i)
    (F G : MvPowerSeries (Fin p) ℂ) (a : Fin p →₀ ℕ) :
    mass ρ (F * G) a ≤ ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a,
      mass ρ F b.1 * mass ρ G b.2 := by
    have h : ∀ i, 0 ≤ ρ i := fun i => (hp i).le
    unfold mass
    rw [MvPowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Finset.prod_nonneg fun i _ => pow_nonneg (h i) _)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b hb
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hb, norm_mul]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    exact le_of_eq (mul_mul_mul_comm _ _ _ _)

def disk (ρ : Fin p → ℝ) (hp : ∀ i, 0 < ρ i) : Subring (MvPowerSeries (Fin p) ℂ) where
  carrier := {F | Summable (mass ρ F)}
  zero_mem' := by change Summable (fun a => mass ρ 0 a); simp [mass]
  one_mem' := by
    change Summable _
    apply summable_of_ne_finset_zero (s := {0})
    intro a ha
    simp [mass, MvPowerSeries.coeff_one, show a ≠ 0 by simpa using ha]
  neg_mem' := by
    intro F h
    change Summable (mass ρ F) at h
    exact h.congr fun a => by simp [mass]
  add_mem' := by
    intro F G hf hg
    change Summable (mass ρ F) at hf
    change Summable (mass ρ G) at hg
    have h : ∀ i, 0 ≤ ρ i := fun i => (hp i).le
    refine Summable.of_nonneg_of_le (fun a => show 0 ≤ mass ρ (F + G) a by
      unfold mass; exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (h i) _)) (fun a => ?_) (hf.add hg)
    simp only [mass, map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Finset.prod_nonneg fun i _ => pow_nonneg (h i) _)
  mul_mem' := by
    intro F G hf hg
    change Summable (mass ρ F) at hf
    change Summable (mass ρ G) at hg
    have h : ∀ i, 0 ≤ ρ i := fun i => (hp i).le
    refine Summable.of_nonneg_of_le (fun a => show 0 ≤ mass ρ (F * G) a by
      unfold mass; exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (h i) _)) (mass_mul ρ hp F G) (convolution hf hg).summable
def term (x : Fin p → ℂ) (F : MvPowerSeries (Fin p) ℂ) (a : Fin p →₀ ℕ) :=
  MvPowerSeries.coeff a F * ∏ i, x i ^ a i

variable {ρ : Fin p → ℝ} {x : Fin p → ℂ}

theorem summable_term {F : MvPowerSeries (Fin p) ℂ} (hf : Summable (mass ρ F))
    (hx : ∀ i, ‖x i‖ ≤ ρ i) : Summable (term x F) := by
  refine Summable.of_norm_bounded hf fun a => ?_
  unfold term mass
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

def diskEval (hp : ∀ i, 0 < ρ i) (hx : ∀ i, ‖x i‖ ≤ ρ i) : disk ρ hp →+* ℂ where
  toFun F := evalPS F.val x
  map_zero' := by simp [evalPS]
  map_one' := by
    change evalPS 1 x = _
    rw [evalPS, tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one]
    · intro a ha; simp [MvPowerSeries.coeff_one, ha]
  map_add' F G := by
    change evalPS (F.val + G.val) x = _
    have hf := summable_term (F := F.val) F.property hx
    have hg := summable_term (F := G.val) G.property hx
    simpa [evalPS, term, map_add, add_mul] using hf.tsum_add hg
  map_mul' F G := by
    change evalPS (F.val * G.val) x = _
    have hf := summable_term (F := F.val) F.property hx
    have hg := summable_term (F := G.val) G.property hx
    refine Eq.trans ?_ (convolution hf hg).tsum_eq
    apply tsum_congr
    intro a
    rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hb]
    simp only [term, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

theorem disk_converges {r : ℝ} (hr : 0 < r)
    (F : disk (fun _ : Fin p => r) (fun _ => hr)) : ConvergesOn F.val r := by
  have h : Summable (mass (fun _ => r) F.val) := F.property
  refine ⟨hr, h.congr fun a => ?_⟩
  rw [mass, Finsupp.sum_fintype _ _ (by simp), Finset.prod_pow_eq_pow_sum]

def wNorm (ρ : Fin p → ℝ) (F : MvPowerSeries (Fin p) ℂ) := ∑' a, mass ρ F a

theorem wNorm_mul (hp : ∀ i, 0 < ρ i) {F G : MvPowerSeries (Fin p) ℂ}
    (hf : Summable (mass ρ F)) (hg : Summable (mass ρ G)) :
    wNorm ρ (F * G) ≤ wNorm ρ F * wNorm ρ G := by
  have hm : Summable (mass ρ (F * G)) := (disk ρ hp).mul_mem hf hg
  exact (hm.tsum_le_tsum (mass_mul ρ hp F G) (convolution hf hg).summable).trans_eq
    (convolution hf hg).tsum_eq

def qPart (b : Fin p →₀ ℕ) (F : MvPowerSeries (Fin p) ℂ) :
    MvPowerSeries (Fin p) ℂ := fun a => MvPowerSeries.coeff (a + b) F

theorem qPart_bound (hp : ∀ i, 0 < ρ i) (b : Fin p →₀ ℕ)
    {F : MvPowerSeries (Fin p) ℂ} (hf : Summable (mass ρ F)) :
    Summable (mass ρ (qPart b F)) ∧
    wNorm ρ (qPart b F) * (∏ i, ρ i ^ b i) ≤ wNorm ρ F := by
  have he : (fun a => mass ρ (qPart b F) a * (∏ i, ρ i ^ b i)) =
      mass ρ F ∘ (fun a => a + b) := by
    funext a
    simp [mass, qPart, MvPowerSeries.coeff_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  have hi : Function.Injective (fun a => a + b) := fun _ _ h => add_right_cancel h
  have hs := hf.comp_injective hi
  constructor
  · rw [← he] at hs
    have hn : (∏ i, ρ i ^ b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (hp i).ne'
    exact (hs.div_const _).congr fun a => mul_div_cancel_right₀ _ hn
  · unfold wNorm
    rw [← tsum_mul_right, he]
    exact Summable.tsum_le_tsum_of_inj _ hi (fun a _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _)) (fun _ => le_rfl) hs hf

private theorem sum_series {ι : Type} (hp : ∀ i, 0 < ρ i)
    (u : ι → MvPowerSeries (Fin p) ℂ) (hu : ∀ n, Summable (mass ρ (u n)))
    (hs : Summable fun n => wNorm ρ (u n)) :
    ∃ Q : MvPowerSeries (Fin p) ℂ, Summable (mass ρ Q) ∧
      ∀ a, HasSum (fun n => MvPowerSeries.coeff a (u n)) (MvPowerSeries.coeff a Q) := by
  have hw (a : Fin p →₀ ℕ) : 0 < ∏ i, ρ i ^ a i :=
    Finset.prod_pos fun i _ => pow_pos (hp i) _
  have h : Summable (fun b : ι × (Fin p →₀ ℕ) => mass ρ (u b.1) b.2) :=
    (summable_prod_of_nonneg (fun b => mul_nonneg (norm_nonneg _) (hw b.2).le)).mpr ⟨hu, hs⟩
  have ht (a : Fin p →₀ ℕ) : Summable fun n => ‖MvPowerSeries.coeff a (u n)‖ := by
    have hh := h.comp_injective (show Function.Injective (fun n => (n, a)) from
      fun _ _ he => (Prod.mk.inj he).1)
    exact (hh.div_const _).congr fun n => mul_div_cancel_right₀ _ (hw a).ne'
  let Q : MvPowerSeries (Fin p) ℂ := fun a => ∑' n, MvPowerSeries.coeff a (u n)
  refine ⟨Q, ?_, fun a => (ht a).of_norm.hasSum⟩
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (norm_nonneg _) (hw a).le)
    (fun a => ?_) h.prod_symm.prod
  change ‖∑' n, MvPowerSeries.coeff a (u n)‖ * (∏ i, ρ i ^ a i) ≤
    ∑' n, ‖MvPowerSeries.coeff a (u n)‖ * (∏ i, ρ i ^ a i)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (ht a)) (hw a).le

theorem division_of_small (hp : ∀ i, 0 < ρ i) (b : Fin p →₀ ℕ)
    {G F : MvPowerSeries (Fin p) ℂ} (hg : Summable (mass ρ G))
    (hf : Summable (mass ρ F)) (hl : wNorm ρ G < ∏ i, ρ i ^ b i) :
    ∃ Q R : MvPowerSeries (Fin p) ℂ, Summable (mass ρ Q) ∧ Summable (mass ρ R) ∧
      F = (MvPowerSeries.monomial b 1 - G) * Q + R ∧ qPart b R = 0 := by
  let t := ∏ i, ρ i ^ b i
  have ht : 0 < t := Finset.prod_pos fun i _ => pow_pos (hp i) _
  have hn (A : MvPowerSeries (Fin p) ℂ) : 0 ≤ wNorm ρ A :=
    tsum_nonneg fun _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _)
  let c := wNorm ρ G / t
  have hc : 0 ≤ c := div_nonneg (hn _) ht.le
  let S := fun A => qPart b (G * A)
  let u := fun n : ℕ => S^[n] (qPart b F)
  have he (n : ℕ) : u (n+1) = S (u n) := Function.iterate_succ_apply' _ _ _
  have hu (n : ℕ) : Summable (mass ρ (u n)) := by
    induction n with
    | zero => exact (qPart_bound hp b hf).1
    | succ n ih =>
      rw [he]
      exact (qPart_bound hp b (show Summable (mass ρ (G * u n)) from
        (disk ρ hp).mul_mem hg ih)).1
  have hb (n : ℕ) : wNorm ρ (u n) ≤ c ^ n * wNorm ρ (u 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [he, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hc)
      unfold c
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      exact (qPart_bound hp b (show Summable (mass ρ (G * u n)) from
        (disk ρ hp).mul_mem hg (hu n))).2.trans (wNorm_mul hp hg (hu n))
  have hs := (summable_geometric_of_lt_one hc ((div_lt_one ht).mpr hl)).mul_right
    (wNorm ρ (u 0))
  obtain ⟨Q, hq, ha⟩ := sum_series hp u hu (Summable.of_nonneg_of_le (fun _ => hn _) hb hs)
  let D := MvPowerSeries.monomial b (1 : ℂ) - G
  have hd : D ∈ disk ρ hp := by
    apply (disk ρ hp).sub_mem _ hg
    change Summable _
    apply summable_of_ne_finset_zero (s := {b})
    intro a h
    simp [mass, MvPowerSeries.coeff_monomial_ne (show a ≠ b by simpa using h)]
  refine ⟨Q, F - D * Q, hq, (disk ρ hp).sub_mem hf ((disk ρ hp).mul_mem hd hq),
    (add_sub_cancel _ _).symm, ?_⟩
  apply MvPowerSeries.ext
  intro a
  have hmul : HasSum (fun n => MvPowerSeries.coeff (a + b) (G * u n))
      (MvPowerSeries.coeff (a + b) (G * Q)) := by
    simp only [MvPowerSeries.coeff_mul]
    exact hasSum_sum fun i _ => (ha i.2).mul_left _
  have ha' := (ha a).tsum_eq
  rw [(ha a).summable.tsum_eq_zero_add] at ha'
  have htail : (fun n => MvPowerSeries.coeff a (u (n+1))) =
      fun n => MvPowerSeries.coeff (a + b) (G * u n) := by
    funext n
    rw [he]
    rfl
  rw [htail, hmul.tsum_eq] at ha'
  change MvPowerSeries.coeff (a + b) F + _ = _ at ha'
  change MvPowerSeries.coeff (a + b) (F - D * Q) = _
  rw [map_zero, map_sub, show D * Q = MvPowerSeries.monomial b 1 * Q - G * Q from sub_mul _ _ _,
    map_sub, add_comm a b, MvPowerSeries.coeff_add_monomial_mul, one_mul, add_comm b a, ← ha']
  abel

theorem shrink_weight (hp : ∀ i, 0 < ρ i) (w : Fin p → ℕ) (b : Fin p →₀ ℕ)
    {G : MvPowerSeries (Fin p) ℂ} (hg : Summable (mass ρ G))
    (hvan : ∀ a, MvPowerSeries.coeff a G ≠ 0 →
      (∑ i, w i * b i) < ∑ i, w i * a i) :
    ∃ σ : Fin p → ℝ, (∀ i, 0 < σ i) ∧ (∀ i, σ i ≤ ρ i) ∧
      Summable (mass σ G) ∧ wNorm σ G < ∏ i, σ i ^ b i := by
  let d := ∑ i, w i * b i
  let B := ∏ i, ρ i ^ b i
  have hB : 0 < B := Finset.prod_pos fun i _ => pow_pos (hp i) _
  have hn : 0 ≤ wNorm ρ G := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _)
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num)
    (show 0 < B / (wNorm ρ G + 1) by positivity))
  obtain ⟨ht1, htB⟩ := lt_min_iff.mp ht'
  let σ := fun i => ρ i * t ^ w i
  have hσ (i) : 0 < σ i := mul_pos (hp i) (pow_pos ht _)
  refine ⟨σ, hσ, fun i => mul_le_of_le_one_right (hp i).le
    (pow_le_one₀ ht.le ht1.le), ?_⟩
  have he (a : Fin p →₀ ℕ) : (∏ i, σ i ^ a i) =
      (∏ i, ρ i ^ a i) * t ^ (∑ i, w i * a i) := by
    simp only [σ, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hle (a) : mass σ G a ≤ mass ρ G a * t ^ (d+1) := by
    by_cases h : MvPowerSeries.coeff a G = 0
    · simp [mass, h]
    unfold mass
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1.le (hvan a h))
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _))
  have hs := hg.mul_right (t ^ (d+1))
  have hs' := Summable.of_nonneg_of_le (fun a => show 0 ≤ mass σ G a from
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hσ i).le _)) hle hs
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans_lt ?_⟩
  rw [tsum_mul_right, he, pow_succ', ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (pow_pos ht d)
  change wNorm ρ G * t < B
  have := (lt_div_iff₀ (by positivity : 0 < wNorm ρ G + 1)).mp htB
  nlinarith

theorem wNorm_nonneg (hp : ∀ i, 0 < ρ i) (F : MvPowerSeries (Fin p) ℂ) :
    0 ≤ wNorm ρ F := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _)

theorem wNorm_one (ρ : Fin p → ℝ) : wNorm ρ 1 = 1 := by
  rw [wNorm, tsum_eq_single 0]
  · simp [mass, MvPowerSeries.coeff_one]
  · intro a ha; simp [mass, MvPowerSeries.coeff_one, ha]

private theorem wNorm_monomial_bound (hp : ∀ i, 0 < ρ i) {r : ℝ} (hr : 0 < r)
    (L : Fin m → disk ρ hp) (hl : ∀ i, wNorm ρ (L i).val ≤ r)
    (a : Fin m →₀ ℕ) :
    wNorm ρ (∏ i, (L i).val ^ a i) ≤ r ^ (a.sum fun _ k => k) := by
  have hpw (i : Fin m) (k : ℕ) : wNorm ρ ((L i).val ^ k) ≤ r ^ k := by
    induction k with
    | zero => simp [wNorm_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (wNorm_mul hp (F := (L i).val ^ k) (G := (L i).val)
        ((disk ρ hp).pow_mem (L i).property _) (L i).property).trans
          (mul_le_mul ih (hl i) (wNorm_nonneg hp _) (pow_nonneg hr.le _))
  rw [Finsupp.sum_fintype _ _ (by simp), ← Finset.prod_pow_eq_pow_sum]
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp [wNorm_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (wNorm_mul hp (F := (L i).val ^ a i) (G := ∏ j ∈ s, (L j).val ^ a j)
      ((disk ρ hp).pow_mem (L i).property _) ((disk ρ hp).prod_mem
        (fun j _ => (disk ρ hp).pow_mem (L j).property _))).trans ?_
    exact mul_le_mul (hpw i _) ih (wNorm_nonneg hp _) (pow_nonneg hr.le _)

private theorem eval_series {ι : Type} (hp : ∀ i, 0 < ρ i)
    (u : ι → MvPowerSeries (Fin p) ℂ) (hu : ∀ n, Summable (mass ρ (u n)))
    (hs : Summable fun n => wNorm ρ (u n)) (Q : MvPowerSeries (Fin p) ℂ)
    (ha : ∀ a, HasSum (fun n => MvPowerSeries.coeff a (u n)) (MvPowerSeries.coeff a Q))
    (x : Fin p → ℂ) (hx : ∀ i, ‖x i‖ ≤ ρ i) :
    evalPS Q x = ∑' n, evalPS (u n) x := by
  have hm : Summable (fun b : ι × (Fin p →₀ ℕ) => mass ρ (u b.1) b.2) :=
    (summable_prod_of_nonneg (fun b => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _))).mpr ⟨hu, hs⟩
  have ht : Summable (fun b : ι × (Fin p →₀ ℕ) => term x (u b.1) b.2) := by
    refine Summable.of_norm_bounded hm fun b => ?_
    unfold term mass
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
  refine Eq.trans ?_ (Summable.tsum_comm (f := fun n b => term x (u n) b) ht)
  · apply tsum_congr
    intro b
    exact ((ha b).mul_right (∏ i, x i ^ b i)).tsum_eq.symm

theorem subst_disk (hp : ∀ i, 0 < ρ i) {r : ℝ}
    (L : Fin m → disk ρ hp) (hl : ∀ i, wNorm ρ (L i).val ≤ r)
    (hc : ∀ i, MvPowerSeries.constantCoeff (L i).val = 0)
    {F : MvPowerSeries (Fin m) ℂ} (hf : ConvergesOn F r) :
    Summable (mass ρ (MvPowerSeries.subst (fun i => (L i).val) F)) ∧
    ∀ x : Fin p → ℂ, (∀ i, ‖x i‖ ≤ ρ i) →
      evalPS (MvPowerSeries.subst (fun i => (L i).val) F) x =
        evalPS F (fun i => evalPS (L i).val x) := by
  let P (a : Fin m →₀ ℕ) := ∏ i, (L i).val ^ a i
  let u (a : Fin m →₀ ℕ) := MvPowerSeries.coeff a F • P a
  have hP (a) : Summable (mass ρ (P a)) := (disk ρ hp).prod_mem
    (fun i _ => (disk ρ hp).pow_mem (L i).property _)
  have he (a) : mass ρ (u a) = fun b => ‖MvPowerSeries.coeff a F‖ * mass ρ (P a) b := by
    funext b
    simp [mass, u, mul_assoc]
  have hu (a) : Summable (mass ρ (u a)) := by rw [he]; exact (hP a).mul_left _
  have hs : Summable fun a => wNorm ρ (u a) := by
    refine Summable.of_nonneg_of_le (fun _ => wNorm_nonneg hp _) (fun a => ?_) hf.2
    rw [wNorm, he, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (wNorm_monomial_bound hp hf.1 L hl a) (norm_nonneg _)
  obtain ⟨Q, hq, ha⟩ := sum_series hp u hu hs
  have hL := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have eq : MvPowerSeries.subst (fun i => (L i).val) F = Q := by
    apply MvPowerSeries.ext
    intro b
    rw [MvPowerSeries.coeff_subst hL, ← tsum_eq_finsum (L := SummationFilter.unconditional (Fin m →₀ ℕ)) (MvPowerSeries.coeff_subst_finite hL F b),
      ← (ha b).tsum_eq]
    apply tsum_congr
    intro a
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp [u, P]
  rw [eq]
  refine ⟨hq, ?_⟩
  intro x hx
  rw [eval_series hp u hu hs Q ha x hx]
  · apply tsum_congr
    intro a
    have ep : evalPS (P a) x = ∏ i, evalPS (L i).val x ^ a i := by
      have hh := map_prod (diskEval hp hx) (fun i => L i ^ a i) Finset.univ
      simp only [map_pow] at hh
      have hval : P a = (∏ i, L i ^ a i).val := by
        have hprod := (map_prod (disk ρ hp).subtype (fun i => L i ^ a i) Finset.univ).symm
        simp only [map_pow] at hprod
        exact hprod
      rw [hval]
      exact hh
    change evalPS (u a) x = MvPowerSeries.coeff a F * ∏ i, evalPS (L i).val x ^ a i
    rw [← ep]
    simp only [u, MvPowerSeries.coeff_smul, mul_assoc, tsum_mul_left, evalPS]

theorem mass_mono {σ : Fin p → ℝ} (hs : ∀ i, 0 < σ i)
    (hle : ∀ i, σ i ≤ ρ i) {F : MvPowerSeries (Fin p) ℂ} (hf : Summable (mass ρ F)) :
    Summable (mass σ F) := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hs i).le _)) (fun a => ?_) hf
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => pow_nonneg (hs i).le _) (fun i _ => pow_le_pow_left₀ (hs i).le (hle i) _))
      (norm_nonneg _)

theorem mass_monomial (ρ : Fin p → ℝ) (b : Fin p →₀ ℕ) (c : ℂ) :
    Summable (mass ρ (MvPowerSeries.monomial b c)) := by
  apply summable_of_ne_finset_zero (s := {b})
  intro a h
  simp [mass, MvPowerSeries.coeff_monomial_ne (show a ≠ b by simpa using h)]

theorem regular_division (hp : ∀ i, 0 < ρ i) (j : Fin p) (d : ℕ)
    {f : MvPowerSeries (Fin p) ℂ} (hf : Summable (mass ρ f))
    (hvan : ∀ k < d, MvPowerSeries.coeff (Finsupp.single j k) f = 0)
    (hne : MvPowerSeries.coeff (Finsupp.single j d) f ≠ 0) :
    ∃ σ : Fin p → ℝ, (∀ i, 0 < σ i) ∧ (∀ i, σ i ≤ ρ i) ∧
      ∀ F : MvPowerSeries (Fin p) ℂ, Summable (mass σ F) →
        ∃ Q R : MvPowerSeries (Fin p) ℂ, Summable (mass σ Q) ∧ Summable (mass σ R) ∧
          F = f * Q + R ∧ qPart (Finsupp.single j d) R = 0 := by
  let b := Finsupp.single j d
  let c := MvPowerSeries.coeff b f
  let Z : MvPowerSeries (Fin p) ℂ := MvPowerSeries.monomial b 1
  let A : MvPowerSeries (Fin p) ℂ := MvPowerSeries.C c⁻¹
  let G := Z - A * f
  let w := fun i => if i = j then 1 else d + 1
  have ha (τ : Fin p → ℝ) : Summable (mass τ A) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro a h
    simp [mass, A, MvPowerSeries.coeff_C, show a ≠ 0 by simpa using h]
  have hg : Summable (mass ρ G) := (disk ρ hp).sub_mem (mass_monomial ρ b 1)
    ((disk ρ hp).mul_mem (ha ρ) hf)
  have he (k : ℕ) : (∑ i, w i * (Finsupp.single j k : Fin p →₀ ℕ) i) = k := by
    simp [w, Finsupp.single_apply]
  have hw (a : Fin p →₀ ℕ) (h : MvPowerSeries.coeff a G ≠ 0) :
      (∑ i, w i * b i) < ∑ i, w i * a i := by
    rw [show (∑ i, w i * b i) = d from he d]
    by_contra! hle
    have eq : a = Finsupp.single j (a j) := by
      ext i
      by_cases hi : i = j
      · simp [hi]
      rw [Finsupp.single_eq_of_ne hi]
      by_contra hn
      have hh := (Finset.single_le_sum (f := fun i => w i * a i)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans hle
      rw [show w i = d + 1 from if_neg hi] at hh
      exact (Nat.not_succ_le_self d) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans hh)
    have hj : a j ≤ d := by rw [← he (a j), ← eq]; exact hle
    apply h
    unfold G Z A
    rw [map_sub, MvPowerSeries.coeff_C_mul]
    rcases hj.eq_or_lt with hh|hh
    · have h' : a = b := eq.trans (by rw [hh])
      rw [h', MvPowerSeries.coeff_monomial_same]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hne).symm
    · have h' : a ≠ b := by intro e; simp [e, b] at hh
      rw [MvPowerSeries.coeff_monomial_ne h', eq, hvan _ hh, mul_zero, sub_zero]
  obtain ⟨σ, hs, hle, hg', hl⟩ := shrink_weight hp w b hg hw
  refine ⟨σ, hs, hle, ?_⟩
  intro F hF
  obtain ⟨Q, R, hQ, hR, h, hq⟩ := division_of_small hs b hg' hF hl
  refine ⟨A * Q, R, (disk σ hs).mul_mem (ha σ) hQ, hR, h.trans ?_, hq⟩
  change (Z - (Z - A * f)) * Q + R = _
  rw [sub_sub_cancel, mul_comm A, mul_assoc]

theorem regular_preparation (hp : ∀ i, 0 < ρ i) (j : Fin p) (d : ℕ)
    {f : MvPowerSeries (Fin p) ℂ} (hf : Summable (mass ρ f))
    (hvan : ∀ k < d, MvPowerSeries.coeff (Finsupp.single j k) f = 0)
    (hne : MvPowerSeries.coeff (Finsupp.single j d) f ≠ 0) :
    ∃ (σ : Fin p → ℝ) (Q W : MvPowerSeries (Fin p) ℂ),
      (∀ i, 0 < σ i) ∧ (∀ i, σ i ≤ ρ i) ∧ Summable (mass σ Q) ∧ Summable (mass σ W) ∧
      W = f * Q ∧ (∀ k < d, MvPowerSeries.coeff (Finsupp.single j k) W = 0) ∧
      qPart (Finsupp.single j d) W = 1 ∧ MvPowerSeries.constantCoeff Q ≠ 0 := by
  obtain ⟨σ, hs, hle, div⟩ := regular_division hp j d hf hvan hne
  let b := Finsupp.single j d
  obtain ⟨Q, R, hQ, _, he, hr⟩ := div _ (mass_monomial σ b 1)
  have hw : qPart b (f * Q) = 1 := by
    apply MvPowerSeries.ext
    intro a
    have hz : MvPowerSeries.coeff (a + b) R = 0 := by
      exact (congrArg (MvPowerSeries.coeff a) hr).trans (map_zero _)
    have h := congrArg (MvPowerSeries.coeff (a + b)) he
    simp only [map_add, hz, add_zero, MvPowerSeries.coeff_monomial, add_eq_right] at h
    change MvPowerSeries.coeff (a + b) (f * Q) = _
    rw [← h, MvPowerSeries.coeff_one]
  have low (k : ℕ) (hk : k ≤ d) :
      MvPowerSeries.coeff (Finsupp.single j k) (f * Q) =
        MvPowerSeries.coeff (Finsupp.single j k) f * MvPowerSeries.constantCoeff Q := by
    rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single j k, 0)]
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    · rintro ⟨a, c⟩ hac hne'
      have h : a + c = Finsupp.single j k := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
      have hh (i : Fin p) := DFunLike.congr_fun h i
      simp only [Finsupp.add_apply] at hh
      have eq : a = Finsupp.single j (a j) := by
        ext i
        by_cases hi : i = j
        · simp [hi]
        specialize hh i
        rw [Finsupp.single_eq_of_ne hi] at hh ⊢
        omega
      have hlt : a j < k := by
        specialize hh j
        rw [Finsupp.single_eq_same] at hh
        by_contra! hge
        have ha : a = Finsupp.single j k := eq.trans (by rw [show a j = k by omega])
        rw [ha] at h
        exact hne' (Prod.ext ha (add_eq_left.mp h))
      change MvPowerSeries.coeff a f * MvPowerSeries.coeff c Q = _
      rw [eq, hvan _ (hlt.trans_le hk), zero_mul]
    · simp
  refine ⟨σ, Q, f * Q, hs, hle, hQ, (disk σ hs).mul_mem (mass_mono hs hle hf) hQ,
    rfl, fun k hk => by rw [low k hk.le, hvan k hk, zero_mul], hw, ?_⟩
  intro h
  have hh : MvPowerSeries.coeff (0 + b) (f * Q) = MvPowerSeries.coeff 0 1 :=
    congrArg (MvPowerSeries.coeff 0) hw
  rw [zero_add, low d le_rfl, h, mul_zero, MvPowerSeries.coeff_one, if_pos rfl] at hh
  exact zero_ne_one hh

end Norm

def diskSubst {r : ℝ} (hr : 0 < r) {η : Fin p → PowerSeries ℂ}
    (hη : ∀ i, PowerSeries.constantCoeff (η i) = 0) :
    disk (fun _ : Fin p => r) (fun _ => hr) →+* PowerSeries ℂ :=
  (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hη)).toRingHom.comp
    (disk (fun _ : Fin p => r) (fun _ => hr)).subtype

theorem diskSubst_apply {r : ℝ} (hr : 0 < r) {η : Fin p → PowerSeries ℂ}
    (hη : ∀ i, PowerSeries.constantCoeff (η i) = 0)
    (F : disk (fun _ : Fin p => r) (fun _ => hr)) :
    diskSubst hr hη F = MvPowerSeries.subst η F.val := by
  rw [← MvPowerSeries.coe_substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hη)]
  rfl

theorem prepared_curve (ih : CurveSelection p) {r : ℝ} (hr : 0 < r)
    (W : Polynomial (disk (fun _ : Fin p => r) (fun _ => hr)))
    (R : Fin m → Polynomial (disk (fun _ : Fin p => r) (fun _ => hr)))
    (hw : W.Monic) (hd : W.natDegree ≠ 0)
    (hv : ∀ k < W.natDegree, MvPowerSeries.constantCoeff (W.coeff k).val = 0)
    (a : ℕ → Fin p → ℂ) (ha : ∀ k, a k ≠ 0)
    (hb : ∀ k i, ‖a k i‖ < r) (ht : Tendsto a atTop (𝓝 0))
    (z : ℕ → ℂ)
    (hz : ∀ k, (W.map (diskEval (fun _ => hr) (fun i => (hb k i).le))).eval (z k) = 0)
    (hzR : ∀ k j, ((R j).map (diskEval (fun _ => hr) (fun i => (hb k i).le))).eval (z k) = 0) :
    ∃ (η : Fin p → PowerSeries ℂ) (hη : ∀ i, PowerSeries.constantCoeff (η i) = 0)
      (ζ : PowerSeries ℂ), (∃ i, η i ≠ 0) ∧ PowerSeries.constantCoeff ζ = 0 ∧
      (W.map (diskSubst hr hη)).eval ζ = 0 ∧
      ∀ j, ((R j).map (diskSubst hr hη)).eval ζ = 0 := by
  classical
  let H := eliminant W R
  let e := (Fintype.equivFin H.support).symm
  let F := fun i => MvPolynomial.coeff (e i).val H
  have hzero (k i) : evalPS (F i).val (a k) = 0 := by
    let φ := diskEval (fun _ => hr) (fun j => (hb k j).le)
    exact (map_zero_iff_support_coeff φ H).mp
      (eliminant_vanishes φ W R hd (z k) (hz k) (hzR k)) _ (e i).property
  obtain ⟨η, hc, ⟨i, hi⟩, he⟩ := ih _ (fun i => (F i).val) r (fun i => disk_converges hr (F i))
    ⟨a, ha, hb, ht, hzero⟩
  have h : MvPolynomial.map (diskSubst hr hc) H = 0 := by
    rw [map_zero_iff_support_coeff]
    intro b hb'
    obtain ⟨j, hj⟩ := e.surjective ⟨b, hb'⟩
    specialize he j
    unfold F at he
    rw [hj] at he
    rw [diskSubst_apply]
    exact he
  obtain ⟨N, hN, ζ, hζ, hwζ, hrζ⟩ := lift_eliminant (diskSubst hr hc) W R hw
    (by
      intro k hk
      rw [diskSubst_apply]
      exact MvPowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hc) hc (hv k hk)) h
  let θ := fun j => ramifyPS N hN (η j)
  have hθ : ∀ j, PowerSeries.constantCoeff (θ j) = 0 := fun j =>
    (constantCoeff_ramifyPS N hN _).trans (hc j)
  have eq : diskSubst hr hθ = (ramifyPS N hN).comp (diskSubst hr hc) := by
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply, diskSubst_apply, diskSubst_apply]
    apply PowerSeries.ext
    intro n
    rw [coeff_ramifyPS]
    have aux (a : Fin p →₀ ℕ) :
        a.prod (fun j k => θ j ^ k) = ramifyPS N hN (a.prod fun j k => η j ^ k) := by
      simp [Finsupp.prod, map_prod, θ]
    have hcoeff (k : ℕ) (g : PowerSeries ℂ) :
        MvPowerSeries.coeff (Finsupp.single () k) g = PowerSeries.coeff k g := rfl
    rw [← hcoeff, ← hcoeff, MvPowerSeries.coeff_subst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hθ),
      MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hc)]
    simp only [aux, hcoeff, coeff_ramifyPS]
    by_cases hn : N ∣ n <;> simp [hn]
  refine ⟨θ, hθ, ζ, ⟨i, fun hi' => hi (ramifyPS_injective N hN
    (hi'.trans (map_zero _).symm))⟩, hζ, ?_⟩
  rw [eq]
  exact ⟨hwζ, hrζ⟩

section Slices

def splitIndex (p : ℕ) : (ℕ × (Fin p →₀ ℕ)) ≃ (Fin (p+1) →₀ ℕ) where
  toFun b := Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => b.2 i) b.1)
  invFun a := (a (Fin.last p), Finsupp.equivFunOnFinite.symm (fun i => a i.castSucc))
  left_inv := by
    rintro ⟨k, a⟩
    apply Prod.ext
    · simp
    · ext i; simp
  right_inv := by
    intro a
    ext i
    cases i using Fin.lastCases <;> simp

theorem split_prod {A : Type} [CommMonoid A] (x : Fin (p+1) → A) (k : ℕ) (a : Fin p →₀ ℕ) :
    (∏ i, x i ^ splitIndex p (k, a) i) =
      (∏ i : Fin p, x i.castSucc ^ a i) * x (Fin.last p) ^ k := by
  rw [Fin.prod_univ_castSucc]
  simp [splitIndex]

def slice (F : MvPowerSeries (Fin (p+1)) ℂ) (k : ℕ) : MvPowerSeries (Fin p) ℂ :=
  fun a => MvPowerSeries.coeff (splitIndex p (k, a)) F

def layer (F : MvPowerSeries (Fin (p+1)) ℂ) (k : ℕ) : MvPowerSeries (Fin (p+1)) ℂ :=
  fun a => if a (Fin.last p) = k then MvPowerSeries.coeff a F else 0

variable {F : MvPowerSeries (Fin (p+1)) ℂ} {r : ℝ}

theorem slice_mass (hr : 0 < r) (hf : Summable (mass (fun _ => r) F)) (k : ℕ) :
    Summable (mass (fun _ => r) (slice F k)) := by
  have h := hf.comp_injective (show Function.Injective (fun a => splitIndex p (k,a)) from
    fun _ _ he => (Prod.mk.inj ((splitIndex p).injective he)).2)
  refine (h.div_const (r ^ k)).congr fun a => ?_
  simp only [Function.comp_apply, mass, split_prod, ← mul_assoc]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
  rfl

theorem layer_eval (x : Fin (p+1) → ℂ) (k : ℕ) :
    evalPS (layer F k) x = evalPS (slice F k) (fun i => x i.castSucc) * x (Fin.last p) ^ k := by
  rw [evalPS, ← (splitIndex p).tsum_eq, evalPS, ← tsum_mul_right]
  refine tsum_eq_tsum_of_ne_zero_bij (fun a => (k, a.val)) ?_ ?_ ?_
  · exact fun a b h => Subtype.ext (Prod.mk.inj h).2
  · intro b hb
    by_cases h : b.1 = k
    · exact ⟨⟨b.2, by simpa [Function.mem_support, layer, MvPowerSeries.coeff_apply,
        splitIndex, h, slice, Fin.prod_univ_castSucc, mul_assoc] using hb⟩, Prod.ext h.symm rfl⟩
    · simp [Function.mem_support, MvPowerSeries.coeff_apply, layer, splitIndex, h] at hb
  · intro a
    rw [split_prod]
    simp [layer, slice, MvPowerSeries.coeff_apply, splitIndex, mul_assoc]

theorem layer_subst (η : Fin (p+1) → PowerSeries ℂ)
    (hc : ∀ i, PowerSeries.constantCoeff (η i) = 0) (k : ℕ) :
    MvPowerSeries.subst η (layer F k) =
      MvPowerSeries.subst (fun i : Fin p => η i.castSucc) (slice F k) * η (Fin.last p) ^ k := by
  let T : MvPowerSeries (Fin (p+1)) ℂ := fun a =>
    if a (Fin.last p) = 0 then MvPowerSeries.coeff (a + Finsupp.single (Fin.last p) k) F else 0
  let b := Finsupp.single (Fin.last p) k
  have he : layer F k = T * MvPowerSeries.monomial b 1 := by
    apply MvPowerSeries.ext
    intro a
    obtain ⟨⟨l,c⟩, rfl⟩ := (splitIndex p).surjective a
    have hl : splitIndex p (l,c) (Fin.last p) = l := by simp [splitIndex]
    rw [MvPowerSeries.coeff_mul_monomial]
    change (if splitIndex p (l,c) (Fin.last p) = k then _ else _) = _
    rw [hl]
    by_cases h : b ≤ splitIndex p (l,c)
    · rw [if_pos h, mul_one]
      have hle := h (Fin.last p)
      simp [b, hl] at hle
      change _ = if (splitIndex p (l,c) - b) (Fin.last p) = 0 then
        MvPowerSeries.coeff (splitIndex p (l,c) - b + b) F else 0
      rw [tsub_add_cancel_of_le h, Finsupp.tsub_apply, hl, show b (Fin.last p) = k by simp [b]]
      simp [Nat.sub_eq_zero_iff_le, show l ≤ k ↔ l = k by omega]
    · rw [if_neg h, if_neg]
      intro e
      apply h
      intro i
      by_cases hi : i = Fin.last p
      · simp [hi, b, e, splitIndex]
      · simp [b, Finsupp.single_eq_of_ne hi]
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  rw [he, ← MvPowerSeries.coe_substAlgHom hs, map_mul, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_monomial hs]
  simp only [b, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  congr 1
  apply MvPowerSeries.ext
  intro e
  have hs' := MvPowerSeries.hasSubst_of_constantCoeff_zero (fun i : Fin p => hc i.castSucc)
  rw [MvPowerSeries.coeff_subst hs, MvPowerSeries.coeff_subst hs',
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) (MvPowerSeries.coeff_subst_finite hs T e),
    ← tsum_eq_finsum (L := SummationFilter.unconditional _)
      (MvPowerSeries.coeff_subst_finite hs' (slice F k) e)]
  have heq (a : Fin p →₀ ℕ) : splitIndex p (0,a) + b = splitIndex p (k,a) := by
    ext i
    cases i using Fin.lastCases <;> simp [splitIndex, b]
  have hi : Function.Injective (fun a => splitIndex p (0,a)) := fun _ _ h =>
    (Prod.mk.inj ((splitIndex p).injective h)).2
  have hT (a) : MvPowerSeries.coeff a T = if a (Fin.last p) = 0 then
      MvPowerSeries.coeff (a + b) F else 0 := rfl
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro a
    rw [Finsupp.prod_fintype _ _ (by simp), split_prod, Finsupp.prod_fintype _ _ (by simp)]
    have hz : splitIndex p (0,a) (Fin.last p) = 0 := by simp [splitIndex]
    rw [hT, if_pos hz, heq, pow_zero, mul_one]; rfl
  · intro a ha
    obtain ⟨⟨n,c⟩, rfl⟩ := (splitIndex p).surjective a
    by_cases hn : n = 0
    · exact ⟨c, by rw [hn]⟩
    · simp only [Function.mem_support, hT, show splitIndex p (n,c) (Fin.last p) = n by simp [splitIndex], if_neg hn, zero_smul, ne_eq, not_true_eq_false] at ha

def slicePoly (hr : 0 < r) (hf : Summable (mass (fun _ => r) F)) (d : ℕ) :
    Polynomial (disk (fun _ : Fin p => r) (fun _ => hr)) :=
  ∑ k ∈ Finset.range (d+1), C (⟨slice F k, slice_mass hr hf k⟩ :
    disk (fun _ : Fin p => r) (fun _ => hr)) * X ^ k

theorem slicePoly_coeff (hr : 0 < r) (hf : Summable (mass (fun _ => r) F)) (d k : ℕ) :
    ((slicePoly hr hf d).coeff k).val = if k ≤ d then slice F k else 0 := by
  simp [slicePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split <;> simp_all

theorem layer_sum (d : ℕ) (h : ∀ a : Fin (p+1) →₀ ℕ, d < a (Fin.last p) →
    MvPowerSeries.coeff a F = 0) : F = ∑ k ∈ Finset.range (d+1), layer F k := by
  apply MvPowerSeries.ext
  intro a
  rw [map_sum]
  have he (k) : MvPowerSeries.coeff a (layer F k) =
      if a (Fin.last p) = k then MvPowerSeries.coeff a F else 0 := rfl
  simp only [he, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · exact h a (by omega)

theorem slicePoly_eval (hr : 0 < r) (hf : Summable (mass (fun _ => r) F)) (d : ℕ)
    (h : ∀ a : Fin (p+1) →₀ ℕ, d < a (Fin.last p) → MvPowerSeries.coeff a F = 0)
    (x : Fin (p+1) → ℂ) (hx : ∀ i, ‖x i‖ ≤ r) :
    ((slicePoly hr hf d).map (diskEval (fun _ => hr)
      (x := fun i : Fin p => x i.castSucc) (fun i => hx i.castSucc))).eval (x (Fin.last p)) =
        evalPS F x := by
  have hl (k) : Summable (mass (fun _ => r) (layer F k)) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => pow_nonneg hr.le _)) (fun a => ?_) hf
    have he : MvPowerSeries.coeff a (layer F k) =
        if a (Fin.last p) = k then MvPowerSeries.coeff a F else 0 := rfl
    unfold mass
    rw [he]
    split
    · exact le_rfl
    · rw [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg hr.le _)
  let L := fun k => (⟨layer F k, hl k⟩ : disk (fun _ => r) (fun _ => hr))
  have he : (⟨F, hf⟩ : disk (fun _ => r) (fun _ => hr)) = ∑ k ∈ Finset.range (d+1), L k := by
    apply Subtype.ext
    exact (layer_sum d h).trans (map_sum (disk (fun _ => r) (fun _ => hr)).subtype L
      (Finset.range (d+1))).symm
  change _ = diskEval (fun _ => hr) hx ⟨F, hf⟩
  rw [he, map_sum]
  simp only [slicePoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro k _
  exact (layer_eval x k).symm

theorem slicePoly_subst (hr : 0 < r) (hf : Summable (mass (fun _ => r) F)) (d : ℕ)
    (h : ∀ a : Fin (p+1) →₀ ℕ, d < a (Fin.last p) → MvPowerSeries.coeff a F = 0)
    (η : Fin (p+1) → PowerSeries ℂ) (hc : ∀ i, PowerSeries.constantCoeff (η i) = 0) :
    ((slicePoly hr hf d).map (diskSubst hr (fun i : Fin p => hc i.castSucc))).eval
      (η (Fin.last p)) = MvPowerSeries.subst η F := by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  conv_rhs => rw [layer_sum d h, ← MvPowerSeries.coe_substAlgHom hs, map_sum]
  simp only [slicePoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro k _
  rw [diskSubst_apply, MvPowerSeries.coe_substAlgHom, layer_subst η hc]

end Slices

theorem qPart_high {d : ℕ} {F : MvPowerSeries (Fin (p+1)) ℂ}
    (h : qPart (Finsupp.single (Fin.last p) d) F = 0 ∨
      qPart (Finsupp.single (Fin.last p) d) F = 1)
    (a : Fin (p+1) →₀ ℕ) (ha : d < a (Fin.last p)) : MvPowerSeries.coeff a F = 0 := by
  let b := Finsupp.single (Fin.last p) d
  have hb : b ≤ a := by
    intro i
    by_cases hi : i = Fin.last p
    · simpa [hi, b] using ha.le
    · simp [b, Finsupp.single_eq_of_ne hi]
  have hn : a - b ≠ 0 := by
    intro e
    have hh := DFunLike.congr_fun (tsub_eq_zero_iff_le.mp e |>.antisymm hb) (Fin.last p)
    simp [b] at hh
    omega
  have he : MvPowerSeries.coeff a F = MvPowerSeries.coeff (a - b) (qPart b F) := by
    change _ = MvPowerSeries.coeff (a - b + b) F
    rw [tsub_add_cancel_of_le hb]
  rw [he]
  change qPart b F = 0 ∨ qPart b F = 1 at h
  rcases h with h|h <;> simp [h, MvPowerSeries.coeff_one, hn]

theorem slice_top {d : ℕ} {F : MvPowerSeries (Fin (p+1)) ℂ}
    (h : qPart (Finsupp.single (Fin.last p) d) F = 1) : slice F d = 1 := by
  apply MvPowerSeries.ext
  intro a
  have he : splitIndex p (0,a) + Finsupp.single (Fin.last p) d = splitIndex p (d,a) := by
    ext i
    cases i using Fin.lastCases <;> simp [splitIndex]
  have hz : splitIndex p (0,0) = 0 := by
    ext i
    cases i using Fin.lastCases <;> simp [splitIndex]
  have hi : splitIndex p (0,a) = 0 ↔ a = 0 := by
    rw [← hz, (splitIndex p).injective.eq_iff]
    simp
  change MvPowerSeries.coeff (splitIndex p (d,a)) F = _
  rw [← he]
  change MvPowerSeries.coeff (splitIndex p (0,a)) (qPart _ F) = _
  simp [h, MvPowerSeries.coeff_one, hi]

theorem slice_constant (F : MvPowerSeries (Fin (p+1)) ℂ) (k : ℕ) :
    MvPowerSeries.constantCoeff (slice F k) =
      MvPowerSeries.coeff (Finsupp.single (Fin.last p) k) F := by
  have he : splitIndex p (k,0) = Finsupp.single (Fin.last p) k := by
    ext i
    cases i using Fin.lastCases <;> simp [splitIndex]
  rw [← he, ← MvPowerSeries.coeff_zero_eq_constantCoeff]
  rfl

theorem evalPS_origin (F : MvPowerSeries (Fin p) ℂ) :
    evalPS F 0 = MvPowerSeries.constantCoeff F := by
  rw [evalPS, tsum_eq_single 0]
  · simp
  · intro a ha
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (Finsupp.ext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

theorem projected_curve (ih : CurveSelection p) {r : ℝ} (hr : 0 < r)
    (W : MvPowerSeries (Fin (p+1)) ℂ) (R : Fin m → MvPowerSeries (Fin (p+1)) ℂ)
    (hw : Summable (mass (fun _ => r) W)) (hR : ∀ j, Summable (mass (fun _ => r) (R j)))
    (d : ℕ) (hd : d ≠ 0)
    (hv : ∀ k < d, MvPowerSeries.coeff (Finsupp.single (Fin.last p) k) W = 0)
    (hq : qPart (Finsupp.single (Fin.last p) d) W = 1)
    (hrq : ∀ j, qPart (Finsupp.single (Fin.last p) d) (R j) = 0)
    (a : ℕ → Fin (p+1) → ℂ) (ha : ∀ k, a k ≠ 0)
    (hb : ∀ k i, ‖a k i‖ < r) (ht : Tendsto a atTop (𝓝 0))
    (hz : ∀ k, evalPS W (a k) = 0) (hzR : ∀ k j, evalPS (R j) (a k) = 0) :
    ∃ η : Fin (p+1) → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (η i) = 0) ∧
      (∃ i, η i ≠ 0) ∧ MvPowerSeries.subst η W = 0 ∧
      ∀ j, MvPowerSeries.subst η (R j) = 0 := by
  let P := slicePoly hr hw d
  let S := fun j => slicePoly hr (hR j) d
  have hp : P.natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => Subtype.ext ?_
    rw [slicePoly_coeff, if_neg hk.not_ge]
    rfl
  have htop : P.coeff d = 1 := by
    apply Subtype.ext
    rw [slicePoly_coeff, if_pos le_rfl, slice_top hq]
    rfl
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hp (htop ▸ one_ne_zero)
  have hm := monic_of_natDegree_le_of_coeff_eq_one d hp htop
  have hconst (k) (hk : k < P.natDegree) : MvPowerSeries.constantCoeff (P.coeff k).val = 0 := by
    rw [hdeg] at hk
    rw [slicePoly_coeff, if_pos hk.le, slice_constant, hv k hk]
  let b := fun k (i : Fin p) => a k i.castSucc
  let z := fun k => a k (Fin.last p)
  let φ := fun k => diskEval (fun _ => hr) (x := b k) (fun i => (hb k i.castSucc).le)
  have he (k) : (P.map (φ k)).eval (z k) = 0 :=
    (slicePoly_eval hr hw d (qPart_high (.inr hq)) (a k) (fun i => (hb k i).le)).trans (hz k)
  have hn (k) : b k ≠ 0 := by
    intro h
    have hmap : P.map (φ k) = X ^ d := by
      ext l
      rw [coeff_map, coeff_X_pow]
      rcases lt_trichotomy l d with hl|hl|hl
      · rw [if_neg hl.ne]
        change evalPS (P.coeff l).val (b k) = _
        rw [h, evalPS_origin, hconst l (by omega)]
      · rw [hl, if_pos rfl, htop, map_one]
      · rw [if_neg hl.ne', coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hz' := he k
    rw [hmap, eval_pow, eval_X] at hz'
    apply ha k
    funext i
    cases i using Fin.lastCases with
    | last => exact eq_zero_of_pow_eq_zero hz'
    | cast i => exact congrFun h i
  have ht' : Tendsto b atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp ht i.castSucc
  obtain ⟨η, hc, ζ, ⟨i, hi⟩, hζ, hP, hS⟩ := prepared_curve ih hr P S hm
    (by omega) hconst b hn (fun k i => hb k i.castSucc) ht' z he
    (fun k j => (slicePoly_eval hr (hR j) d (qPart_high (.inl (hrq j))) (a k)
      (fun i => (hb k i).le)).trans (hzR k j))
  let θ : Fin (p+1) → PowerSeries ℂ := Fin.snoc η ζ
  have hθ : ∀ i, PowerSeries.constantCoeff (θ i) = 0 := by
    intro l
    cases l using Fin.lastCases <;> simp [θ, hc, hζ]
  refine ⟨θ, hθ, ⟨i.castSucc, by simpa [θ] using hi⟩, ?_, ?_⟩
  · rw [← slicePoly_subst hr hw d (qPart_high (.inr hq)) θ hθ]
    simpa [θ, P] using hP
  · intro j
    rw [← slicePoly_subst hr (hR j) d (qPart_high (.inl (hrq j))) θ hθ]
    simpa [θ, S] using hS j

theorem small_tail {a : ℕ → Fin p → ℂ} (ht : Tendsto a atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∀ k i, ‖a (k+n) i‖ < r := by
  have he : ∀ᶠ k in atTop, ∀ i, ‖a k i‖ < r := by
    refine eventually_all.mpr fun i => ?_
    exact ((tendsto_pi_nhds.mp ht i).norm).eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  exact ⟨n, fun k => hn _ (Nat.le_add_left _ _)⟩

private theorem eval_mul_disk {r : ℝ} (hr : 0 < r)
    {F G : MvPowerSeries (Fin p) ℂ} (hf : Summable (mass (fun _ => r) F))
    (hg : Summable (mass (fun _ => r) G)) {x : Fin p → ℂ} (hx : ∀ i, ‖x i‖ < r) :
    evalPS (F * G) x = evalPS F x * evalPS G x := by
  let φ := diskEval (ρ := fun _ => r) (x := x) (fun _ => hr) (fun i => (hx i).le)
  have he := map_mul φ ⟨F, hf⟩ ⟨G, hg⟩
  exact he

theorem regular_curve (ih : CurveSelection p) {ρ : Fin (p+1) → ℝ} (hp : ∀ i, 0 < ρ i)
    (F : Fin m → MvPowerSeries (Fin (p+1)) ℂ) (hf : ∀ j, Summable (mass ρ (F j)))
    (j : Fin m) (d : ℕ) (hd : d ≠ 0)
    (hv : ∀ k < d, MvPowerSeries.coeff (Finsupp.single (Fin.last p) k) (F j) = 0)
    (hne : MvPowerSeries.coeff (Finsupp.single (Fin.last p) d) (F j) ≠ 0)
    (a : ℕ → Fin (p+1) → ℂ) (ha : ∀ k, a k ≠ 0) (ht : Tendsto a atTop (𝓝 0))
    (hz : ∀ k j, evalPS (F j) (a k) = 0) :
    ∃ η : Fin (p+1) → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (η i) = 0) ∧
      (∃ i, η i ≠ 0) ∧ ∀ l, MvPowerSeries.subst η (F l) = 0 := by
  obtain ⟨σ, U, W, hs, hle, hu, hw, he, hl, hq, _⟩ :=
    regular_preparation hp (Fin.last p) d (hf j) hv hne
  have htop : MvPowerSeries.coeff (Finsupp.single (Fin.last p) d) W ≠ 0 := by
    rw [← slice_constant, slice_top hq, map_one]
    exact one_ne_zero
  obtain ⟨τ, hτ, hτσ, div⟩ := regular_division hs (Fin.last p) d hw hl htop
  choose Q R hQ hR heq hrq using fun l => div (F l)
    (mass_mono hτ (fun i => (hτσ i).trans (hle i)) (hf l))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  let r := τ i
  have hr : 0 < r := hτ i
  have mono {A : MvPowerSeries (Fin (p+1)) ℂ} (h : Summable (mass τ A)) :
      Summable (mass (fun _ => r) A) := mass_mono (fun _ => hr) (fun l => hi l (Finset.mem_univ _)) h
  have hw' := mono (mass_mono hτ hτσ hw)
  obtain ⟨n, hn⟩ := small_tail ht hr
  have hwz (k) : evalPS W (a (k+n)) = 0 := by
    rw [he, eval_mul_disk hr (mono (mass_mono hτ (fun l => (hτσ l).trans (hle l)) (hf j)))
      (mono (mass_mono hτ hτσ hu)) (hn k), hz, zero_mul]
  have hrz (k l) : evalPS (R l) (a (k+n)) = 0 := by
    have hh := hz (k+n) l
    have hm : Summable (mass (fun _ => r) (W * Q l)) :=
      (disk (fun _ => r) (fun _ => hr)).mul_mem hw' (mono (hQ l))
    have hadd : evalPS (W * Q l + R l) (a (k+n)) =
        evalPS (W * Q l) (a (k+n)) + evalPS (R l) (a (k+n)) := by
      let φ := diskEval (ρ := fun _ => r) (x := a (k+n)) (fun _ => hr) (fun t => (hn k t).le)
      have hh' := map_add φ ⟨W * Q l, hm⟩ ⟨R l, mono (hR l)⟩
      exact hh'
    rwa [heq l, hadd, eval_mul_disk hr hw' (mono (hQ l)) (hn k), hwz, zero_mul, zero_add] at hh
  obtain ⟨η, hc, hη, hwη, hrη⟩ := projected_curve ih hr W R hw' (fun l => mono (hR l))
    d hd hl hq hrq (fun k => a (k+n)) (fun k => ha _) hn
    (ht.comp (tendsto_add_atTop_nat n)) hwz hrz
  refine ⟨η, hc, hη, fun l => ?_⟩
  have hh := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  rw [heq l, ← MvPowerSeries.coe_substAlgHom hh, map_add, map_mul,
    MvPowerSeries.coe_substAlgHom, hwη, hrη, zero_mul, zero_add]

section Direction

def ray (j : Fin p) (v : Fin p → ℂ) (i : Fin p) : MvPowerSeries (Fin p) ℂ :=
  MvPowerSeries.C (v i) * MvPowerSeries.X j

theorem ray_zero (j : Fin p) (v : Fin p → ℂ) (i : Fin p) :
    MvPowerSeries.constantCoeff (ray j v i) = 0 := by simp [ray]

theorem exists_ray (j : Fin p) {F : MvPowerSeries (Fin p) ℂ} (hf : F ≠ 0) :
    ∃ v : Fin p → ℂ, v j ≠ 0 ∧ MvPowerSeries.subst (ray j v) F ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, MvPowerSeries.coeff a F ≠ 0 := by
    by_contra! h
    exact hf (MvPowerSeries.ext fun a => by rw [h, map_zero])
  let d := ∑ i, a i
  let s := (Finset.univ.piAntidiag d).map
    (Finsupp.equivFunOnFinite (α := Fin p) (M := ℕ)).symm.toEmbedding
  have mem (b : Fin p →₀ ℕ) : b ∈ s ↔ (∑ i, b i) = d := by
    simp [s, Finset.mem_piAntidiag]
  let P : MvPolynomial (Fin p) ℂ := ∑ b ∈ s,
    MvPolynomial.monomial b (MvPowerSeries.coeff b F)
  have hn : P ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.coeff a) h
    simp [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (mem a).mpr rfl, ha] at hh
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v (P * MvPolynomial.X j) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hn (MvPolynomial.X_ne_zero j)) (MvPolynomial.funext fun v => by
      rw [h, map_zero])
  rw [map_mul, MvPolynomial.eval_X] at hv
  refine ⟨v, right_ne_zero_of_mul hv, ?_⟩
  intro h
  apply left_ne_zero_of_mul hv
  have he : MvPowerSeries.coeff (Finsupp.single j d) (MvPowerSeries.subst (ray j v) F) =
      MvPolynomial.eval v P := by
    rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero (ray_zero j v))]
    have aux (b : Fin p →₀ ℕ) :
        MvPowerSeries.coeff (Finsupp.single j d) (b.prod fun i n => ray j v i ^ n) =
        if (∑ i, b i) = d then b.prod (fun i n => v i ^ n) else 0 := by
      rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
      simp only [ray, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
      simp [eq_comm, (Finsupp.single_injective j).eq_iff]
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · unfold P
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [aux, if_pos ((mem b).mp hb), MvPolynomial.eval_monomial, smul_eq_mul]
    · intro b hb
      by_contra hbs
      simp only [Function.mem_support, aux, if_neg (mt (mem b).mpr hbs), smul_zero, ne_eq, not_true_eq_false] at hb
  rw [← he, h, map_zero]

theorem axis_detect (j : Fin p) {F : MvPowerSeries (Fin p) ℂ}
    (h : MvPowerSeries.subst (ray j (fun i => if i = j then 1 else 0)) F ≠ 0) :
    ∃ d, MvPowerSeries.coeff (Finsupp.single j d) F ≠ 0 := by
  by_contra! he
  apply h
  apply MvPowerSeries.ext
  intro b
  rw [map_zero, MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (ray_zero _ _))]
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  by_cases ha : a = Finsupp.single j (a j)
  · rw [ha, he, zero_smul]
  obtain ⟨i, hi, hn⟩ : ∃ i, i ≠ j ∧ a i ≠ 0 := by
    by_contra! hh
    apply ha
    ext i
    by_cases hi : i = j
    · simp [hi]
    · simp [Finsupp.single_eq_of_ne hi, hh i hi]
  rw [Finsupp.prod_fintype _ _ (by simp), Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [ray, hi, hn]), map_zero, smul_zero]

end Direction

def shearForm (j : Fin p) (v : Fin p → ℂ) (i : Fin p) : MvPowerSeries (Fin p) ℂ :=
  ray j v i + if i = j then 0 else MvPowerSeries.X i

theorem shear_zero (j : Fin p) (v : Fin p → ℂ) (i : Fin p) :
    MvPowerSeries.constantCoeff (shearForm j v i) = 0 := by
  unfold shearForm
  split <;> simp [ray_zero]

theorem subst_shear {ι : Type} {η : Fin p → MvPowerSeries ι ℂ}
    (hs : MvPowerSeries.HasSubst η) (j : Fin p) (v : Fin p → ℂ) (i : Fin p) :
    MvPowerSeries.subst η (shearForm j v i) =
      MvPowerSeries.C (v i) * η j + if i = j then 0 else η i := by
  rw [shearForm, ray, ← MvPowerSeries.coe_substAlgHom hs, map_add, map_mul]
  split
  · rw [map_zero, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X hs]
  · rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs]

theorem shear_axis (j : Fin p) (v : Fin p → ℂ) (F : MvPowerSeries (Fin p) ℂ)
    (h : MvPowerSeries.subst (ray j v) F ≠ 0) :
    ∃ d, MvPowerSeries.coeff (Finsupp.single j d) (MvPowerSeries.subst (shearForm j v) F) ≠ 0 := by
  apply axis_detect
  let w := fun i => if i = j then (1 : ℂ) else 0
  have hw := MvPowerSeries.hasSubst_of_constantCoeff_zero (ray_zero j w)
  rw [MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (shear_zero j v)) hw]
  have eq : (fun i => MvPowerSeries.subst (ray j w) (shearForm j v i)) = ray j v := by
    funext i
    rw [subst_shear hw]
    by_cases hi : i = j <;> simp [hi, ray, w]
  rw [eq]
  exact h

theorem ray_monomial (j : Fin p) (v : Fin p → ℂ) (i : Fin p) :
    ray j v i = MvPowerSeries.monomial (Finsupp.single j 1) (v i) := by
  rw [ray, MvPowerSeries.X_def, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

theorem shear_bound {r : ℝ} (hr : 0 < r) (j : Fin p) (v : Fin p → ℂ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, Summable (mass (fun _ => t) (shearForm j v i)) ∧
      wNorm (fun _ => t) (shearForm j v i) ≤ r ∧
      ∀ x : Fin p → ℂ, (∀ l, ‖x l‖ < t) →
        evalPS (shearForm j v i) x = v i * x j + if i = j then 0 else x i := by
  let t := r / (‖v‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have hnorm (l : Fin p) (c : ℂ) :
      wNorm (fun _ => t) (MvPowerSeries.monomial (Finsupp.single l 1) c) = ‖c‖ * t := by
    rw [wNorm, tsum_eq_single (Finsupp.single l 1)]
    · simp [mass, Finsupp.single_apply]
    · intro a ha; simp [mass, MvPowerSeries.coeff_monomial_ne ha]
  have heval (l : Fin p) (c : ℂ) (x : Fin p → ℂ) :
      evalPS (MvPowerSeries.monomial (Finsupp.single l 1) c) x = c * x l := by
    rw [evalPS, tsum_eq_single (Finsupp.single l 1)]
    · simp [Finsupp.single_apply]
    · intro a ha; simp [MvPowerSeries.coeff_monomial_ne ha]
  refine ⟨t, ht, fun i => ?_⟩
  let A := MvPowerSeries.monomial (Finsupp.single j 1) (v i)
  let B : MvPowerSeries (Fin p) ℂ := if i = j then 0 else MvPowerSeries.X i
  have ha : Summable (mass (fun _ => t) A) := mass_monomial _ _ _
  have hb : Summable (mass (fun _ => t) B) := by
    unfold B
    split
    · exact (disk (fun _ => t) (fun _ => ht)).zero_mem
    · rw [MvPowerSeries.X_def]; exact mass_monomial _ _ _
  have hab : Summable (mass (fun _ => t) (A + B)) :=
    (disk (fun _ => t) (fun _ => ht)).add_mem ha hb
  rw [shearForm, ray_monomial]
  refine ⟨hab, ?_, ?_⟩
  · have hle : wNorm (fun _ => t) (A + B) ≤ wNorm (fun _ => t) A + wNorm (fun _ => t) B := by
      unfold wNorm
      rw [← ha.tsum_add hb]
      apply hab.tsum_le_tsum _ (ha.add hb)
      intro a
      simp only [mass, map_add, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _)
        (Finset.prod_nonneg fun _ _ => pow_nonneg ht.le _)
    have hB : wNorm (fun _ => t) B ≤ t := by
      unfold B
      split
      · simpa [wNorm, mass] using ht.le
      · rw [MvPowerSeries.X_def, hnorm, norm_one, one_mul]
    refine hle.trans ?_
    unfold A
    rw [hnorm]
    refine (add_le_add (mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) ht.le) hB).trans_eq ?_
    rw [← add_one_mul]
    unfold t
    field_simp
  · intro x hx
    let φ := diskEval (ρ := fun _ => t) (x := x) (fun _ => ht) (fun l => (hx l).le)
    have hadd : evalPS (A + B) x = evalPS A x + evalPS B x := by
      have hh := map_add φ ⟨A, ha⟩ ⟨B, hb⟩
      exact hh
    refine hadd.trans ?_
    unfold A B
    rw [heval]
    split
    · simp [evalPS]
    · rw [MvPowerSeries.X_def, heval, one_mul]

theorem shear_curve (j : Fin p) (v : Fin p → ℂ) (hv : v j ≠ 0)
    (F : Fin m → MvPowerSeries (Fin p) ℂ)
    (η : Fin p → PowerSeries ℂ) (hc : ∀ i, PowerSeries.constantCoeff (η i) = 0)
    (hn : ∃ i, η i ≠ 0)
    (hz : ∀ l, MvPowerSeries.subst η (MvPowerSeries.subst (shearForm j v) (F l)) = 0) :
    ∃ θ : Fin p → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (θ i) = 0) ∧
      (∃ i, θ i ≠ 0) ∧ ∀ l, MvPowerSeries.subst θ (F l) = 0 := by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have ht := MvPowerSeries.hasSubst_of_constantCoeff_zero (shear_zero j v)
  refine ⟨fun i => MvPowerSeries.subst η (shearForm j v i),
    fun i => MvPowerSeries.constantCoeff_subst_eq_zero hs hc (shear_zero j v i), ?_,
    fun l => (MvPowerSeries.subst_comp_subst_apply ht hs (F l)).symm.trans (hz l)⟩
  by_contra! h
  have hC : (MvPowerSeries.C (v j) : MvPowerSeries Unit ℂ) ≠ 0 := by
    intro e
    apply hv
    simpa using congrArg MvPowerSeries.constantCoeff e
  have hj := h j
  rw [subst_shear hs, if_pos rfl, add_zero] at hj
  have he := (mul_eq_zero.mp hj).resolve_left hC
  obtain ⟨i, hi⟩ := hn
  by_cases hh : i = j
  · exact hi (hh.symm ▸ he)
  · specialize h i
    rw [subst_shear hs, if_neg hh, he, mul_zero, zero_add] at h
    exact hi h

theorem shear_sequence (j : Fin p) (v : Fin p → ℂ) (hv : v j ≠ 0)
    (a : ℕ → Fin p → ℂ) (ha : ∀ k, a k ≠ 0) (ht : Tendsto a atTop (𝓝 0)) :
    ∃ b : ℕ → Fin p → ℂ, (∀ k, b k ≠ 0) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ k i, v i * b k j + (if i = j then 0 else b k i) = a k i := by
  let b := fun k i => if i = j then a k j / v j else a k i - v i * (a k j / v j)
  have he (k i) : v i * b k j + (if i = j then 0 else b k i) = a k i := by
    by_cases hi : i = j
    · simp [hi, b, mul_div_cancel₀ _ hv]
    · simp [b, hi]
  refine ⟨b, ?_, ?_, he⟩
  · intro k hk
    apply ha k
    funext i
    rw [← he k i, hk]
    simp
  · apply tendsto_pi_nhds.mpr
    intro i
    have hh := (tendsto_pi_nhds.mp ht j).div_const (v j)
    by_cases hi : i = j
    · simpa [b, hi] using hh
    · simpa [b, hi] using (tendsto_pi_nhds.mp ht i).sub (hh.const_mul (v i))

private theorem selection_step (ih : CurveSelection p) : CurveSelection (p+1) := by
  classical
  intro m F r hf h
  by_cases hall : ∀ l, F l = 0
  · exact exists_formal_curve_of_zero (Nat.succ_pos p) F hall
  push Not at hall
  obtain ⟨l, hl⟩ := hall
  obtain ⟨a, ha, hb, ht, hz⟩ := h
  let j := Fin.last p
  obtain ⟨v, hv, hray⟩ := exists_ray j hl
  obtain ⟨t, hpos, hL⟩ := shear_bound (hf l).1 j v
  let L : Fin (p+1) → disk (fun _ : Fin (p+1) => t) (fun _ => hpos) :=
    fun i => ⟨shearForm j v i, (hL i).1⟩
  let G := fun u => MvPowerSeries.subst (shearForm j v) (F u)
  have hg (u) := subst_disk (fun _ => hpos) L (fun i => (hL i).2.1) (shear_zero j v) (hf u)
  have hc : MvPowerSeries.constantCoeff (F l) = 0 := by
    rw [← evalPS_origin]
    exact tendsto_nhds_unique ((hf l).tendsto_evalPS hb ht)
      (tendsto_const_nhds.congr (fun k => (hz k l).symm))
  have hg0 : MvPowerSeries.constantCoeff (G l) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (shear_zero j v)) (shear_zero j v) hc
  have hex : ∃ d, MvPowerSeries.coeff (Finsupp.single j d) (G l) ≠ 0 :=
    shear_axis j v (F l) hray
  let d := Nat.find hex
  have hne : MvPowerSeries.coeff (Finsupp.single j d) (G l) ≠ 0 := Nat.find_spec hex
  have hd : d ≠ 0 := by
    intro e
    apply hne
    rw [e, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, hg0]
  have hvan (k) (hk : k < d) : MvPowerSeries.coeff (Finsupp.single j k) (G l) = 0 :=
    not_ne_iff.mp (Nat.find_min hex hk)
  obtain ⟨b, hn, hbt, he⟩ := shear_sequence j v hv a ha ht
  obtain ⟨n, hsmall⟩ := small_tail hbt hpos
  have hzero (k u) : evalPS (G u) (b (k+n)) = 0 := by
    have eq : (fun i => evalPS (L i).val (b (k+n))) = a (k+n) :=
      funext fun i => ((hL i).2.2 _ (hsmall k)).trans (he _ i)
    exact ((hg u).2 _ (fun i => (hsmall k i).le)).trans
      ((congrArg (evalPS (F u)) eq).trans (hz _ u))
  obtain ⟨η, hη, hηn, hηz⟩ := regular_curve ih (fun _ => hpos) G
    (fun u => (hg u).1) l d hd hvan hne (fun k => b (k+n)) (fun k => hn _)
    (hbt.comp (tendsto_add_atTop_nat n)) hzero
  exact shear_curve j v hv F η hη hηn hηz

/-- A common zero set accumulating at the origin contains a nonconstant formal curve. -/
theorem exists_formal_curve_of_accPt :
    ∀ (p : ℕ) (m : ℕ) (F : Fin m → MvPowerSeries (Fin p) ℂ) (r : ℝ),
      (∀ j, ConvergesOn (F j) r) →
      (∃ a : ℕ → (Fin p → ℂ),
        (∀ k, a k ≠ 0) ∧
        (∀ k i, ‖a k i‖ < r) ∧
        Filter.Tendsto a Filter.atTop (nhds 0) ∧
        (∀ k j, evalPS (F j) (a k) = 0)) →
      ∃ η : Fin p → PowerSeries ℂ,
        (∀ i, PowerSeries.constantCoeff (η i) = 0) ∧
        (∃ i, η i ≠ 0) ∧
        (∀ j, MvPowerSeries.subst η (F j) = 0) := by
  intro p
  change CurveSelection p
  induction p with
  | zero => exact exists_formal_curve_of_accPt_le_one (by decide)
  | succ p ih => exact selection_step ih

end
end MO440308.Weierstrass


/-! One-variable Ax–Schanuel for formal power series.

The forms act on all derivations of the generated field. Evaluating their relation
on a commutator gives the closedness identity without choosing coordinates.
A rational linear functional on the constants gives a single integer product
whose order vanishes at every Puiseux embedding.
-/

namespace MO440308.AxSchanuel
noncomputable section
open MO440308.Puiseux PowerSeries

def expSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((n.factorial : ℂ)⁻¹)

def formalExp (z : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.subst z expSeries

private lemma expSeries_eq : expSeries = PowerSeries.exp ℂ := by
  ext n
  simp [expSeries, coeff_exp]

theorem constantCoeff_formalExp (z : PowerSeries ℂ) (hz : constantCoeff z = 0) :
    constantCoeff (formalExp z) = 1 := by
  unfold formalExp
  rw [expSeries_eq]
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero' hz), finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro n hn
    rw [map_pow, show MvPowerSeries.constantCoeff z = 0 from hz, zero_pow hn, smul_zero]

theorem derivative_formalExp (z : PowerSeries ℂ) (hz : constantCoeff z = 0) :
    derivative ℂ (formalExp z) = formalExp z * derivative ℂ z := by
  unfold formalExp
  rw [expSeries_eq, derivative_subst (HasSubst.of_constantCoeff_zero' hz), derivative_exp]

theorem formalExp_zero : formalExp 0 = 1 := by
  apply derivative.ext
  · rw [derivative_formalExp _ (map_zero _), map_zero, mul_zero, derivative_one]
  · rw [constantCoeff_formalExp _ (map_zero _), map_one]

private lemma exp_unique (z f : PowerSeries ℂ) (hz : constantCoeff z = 0)
    (hf : constantCoeff f = 1) (hd : derivative ℂ f = f * derivative ℂ z) :
    f * formalExp (-z) = 1 := by
  have hn : constantCoeff (-z) = 0 := by simp [hz]
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_formalExp _ hn, map_neg, hd, derivative_one,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, hf, constantCoeff_formalExp _ hn, one_mul, map_one]

theorem formalExp_add (z₁ z₂ : PowerSeries ℂ) (h₁ : constantCoeff z₁ = 0)
    (h₂ : constantCoeff z₂ = 0) :
    formalExp (z₁ + z₂) = formalExp z₁ * formalExp z₂ := by
  have h : constantCoeff (z₁ + z₂) = 0 := by simp [h₁, h₂]
  have e := exp_unique _ _ h (constantCoeff_formalExp _ h) (derivative_formalExp _ h)
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e)
  rw [e]
  symm
  apply exp_unique _ _ h
  · rw [map_mul, constantCoeff_formalExp _ h₁, constantCoeff_formalExp _ h₂, one_mul]
  · rw [Derivation.leibniz, derivative_formalExp _ h₁, derivative_formalExp _ h₂, map_add,
      smul_eq_mul, smul_eq_mul]
    ring

theorem formalExp_nsmul (n : ℕ) (z : PowerSeries ℂ) (hz : constantCoeff z = 0) :
    formalExp ((n : ℂ) • z) = formalExp z ^ n := by
  induction n with
  | zero => simp [formalExp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, formalExp_add _ _ _ hz, ih, pow_succ]
    simp [constantCoeff_smul, hz]

private abbrev toLS := MO440308.Puiseux.PowerSeries.toLaurent (L := ℂ)

theorem formalExp_zsmul_toLaurent (m : ℤ) (z : PowerSeries ℂ) (hz : constantCoeff z = 0) :
    toLS (formalExp ((m : ℂ) • z)) = (toLS (formalExp z)) ^ m := by
  cases m with
  | ofNat n => simp [formalExp_nsmul n z hz]
  | negSucc n =>
    rw [Int.cast_negSucc, neg_smul, zpow_negSucc, ← map_pow, ← formalExp_nsmul _ _ hz]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← formalExp_add, neg_add_cancel, formalExp_zero, map_one]
    all_goals simp [constantCoeff_smul, hz]

theorem formalExp_eq_one_iff (z : PowerSeries ℂ) (hz : constantCoeff z = 0) :
    formalExp z = 1 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ formalExp_zero⟩
  have e := derivative_formalExp z hz
  rw [h, derivative_one, one_mul] at e
  exact derivative.ext (e.symm.trans (map_zero _).symm) (hz.trans (map_zero _).symm)

section Forms
variable {F : Type} [Field F] [Algebra ℂ F] {d : ℕ}

private def form (x y : F) : Module.Dual F (Derivation ℂ F F) where
  toFun D := D x - y⁻¹ * D y
  map_add' D E := by simp only [Derivation.add_apply]; ring
  map_smul' c D := by simp only [Derivation.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

private lemma closedForm (x y : F) (D E : Derivation ℂ F F) :
    D (form x y E) - E (form x y D) = form x y ⁅D, E⁆ := by
  change D (E x - y⁻¹ * E y) - E (D x - y⁻¹ * D y) = ⁅D, E⁆ x - y⁻¹ * ⁅D, E⁆ y
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul,
    Derivation.commutator_apply]
  ring

/-- Evaluation on the exponentials bounds the dimension of the derivation space. -/
private lemma dependentForms (x y : Fin d → F)
    (hinj : ∀ D : Derivation ℂ F F, (∀ i, D (y i) = 0) → D = 0)
    (D : Derivation ℂ F F) (hne : D ≠ 0) (hD : ∀ i, form (x i) (y i) D = 0) :
    ∃ f : Fin d → F, f ≠ 0 ∧ ∀ E : Derivation ℂ F F, ∑ i, f i * form (x i) (y i) E = 0 := by
  let e : Derivation ℂ F F →ₗ[F] (Fin d → F) :=
    { toFun := fun E i => E (y i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun E h => hinj E (congrFun h))
  have := FiniteDimensional.of_injective e he
  let w := fun i => form (x i) (y i)
  by_contra! h
  have hw : LinearIndependent F w := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    by_cases h0 : f = 0
    · exact congrFun h0 i
    obtain ⟨E, hE⟩ := h f h0
    exfalso
    apply hE
    have H := congrArg (Module.Dual.eval F _ E) hf
    simp only [map_sum, map_zero, map_smul, smul_eq_mul] at H
    exact H
  have hu := LinearMap.finrank_le_finrank_of_injective he
  rw [Module.finrank_pi, ← Subspace.dual_finrank_eq] at hu
  have hspan := hw.span_eq_top_of_card_eq_finrank' (le_antisymm hw.fintype_card_le_finrank hu)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F hne
  have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker (Module.Dual.eval F _ D) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hD i
  exact hl (hle (show l ∈ Submodule.span F (Set.range w) by rw [hspan]; trivial))

/-- Differentiate a normalized relation of minimal support along the common kernel. -/
private lemma constantRelation (x y : Fin d → F)
    (h : ∃ f : Fin d → F, f ≠ 0 ∧ ∀ E : Derivation ℂ F F, ∑ i, f i * form (x i) (y i) E = 0) :
    ∃ f : Fin d → F, f ≠ 0 ∧ (∀ E : Derivation ℂ F F, ∑ i, f i * form (x i) (y i) E = 0) ∧
      ∀ D : Derivation ℂ F F, (∀ i, form (x i) (y i) D = 0) → ∀ i, D (f i) = 0 := by
  classical
  let R (f : Fin d → F) := ∀ E : Derivation ℂ F F, ∑ i, f i * form (x i) (y i) E = 0
  let s (f : Fin d → F) := Finset.univ.filter fun i => f i ≠ 0
  have ex : ∃ n, ∃ f, f ≠ 0 ∧ R f ∧ (s f).card = n := by
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨_, f, hf, hr, rfl⟩
  obtain ⟨g, hg, hr, hs⟩ := Nat.find_spec ex
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hg
  change g j ≠ 0 at hj
  let f := fun i => (g j)⁻¹ * g i
  have fj : f j = 1 := inv_mul_cancel₀ hj
  have hf : R f := by
    intro E
    simp only [f, mul_assoc, ← Finset.mul_sum, hr E, mul_zero]
  refine ⟨f, fun e => one_ne_zero (fj.symm.trans (congrFun e j)), hf, fun D hD => ?_⟩
  have hd : R (fun i => D (f i)) := by
    intro E
    have H := congrArg D (hf E)
    rw [map_sum, map_zero] at H
    have he := congrArg₂ (· - ·) H (hf ⁅D, E⁆)
    rw [sub_zero, ← Finset.sum_sub_distrib] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz, ← closedForm, hD, map_zero, smul_eq_mul, smul_eq_mul]
    ring
  intro i
  by_contra hi
  have hlt : s (fun k => D (f k)) ⊂ s g := by
    constructor
    · intro k hk
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact fun he => hk (by simp [f, he])
    · intro hu
      have := hu (show j ∈ s g by simp [s, hj])
      simp [s, fj, Derivation.map_one_eq_zero] at this
  have hm := Nat.find_min' ex ⟨_, fun he => hi (congrFun he i), hd, rfl⟩
  exact (not_lt_of_ge hm) ((Finset.card_lt_card hlt).trans_eq hs)

end Forms

section Embedding
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

private lemma extendFinite {E F L : Type} [Field E] [Field F] [Field L]
    [CharZero E] [CharZero L] [IsAlgClosed L] [Algebra E F] [FiniteDimensional E F]
    (g : E →+* LaurentSeries L) :
    ∃ (N : ℕ) (hN : 0 < N) (φ : F →+* LaurentSeries L),
      ∀ a, φ (algebraMap E F a) = ramifyLS N hN (g a) := by
  let b := Field.powerBasisOfFiniteOfSeparable E F
  have hi := IsIntegral.of_finite E b.gen
  have hm := minpoly.monic hi
  obtain ⟨N, hN, z, hz⟩ := exists_root_laurent ((minpoly E b.gen).map g) (hm.map g)
    (by rw [hm.natDegree_map]; exact minpoly.natDegree_pos hi)
  let r := (ramifyLS N hN).comp g
  let := r.toAlgebra
  have he : Polynomial.aeval z (minpoly E b.gen) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map] at hz
    exact hz
  exact ⟨N, hN, (b.lift z he).toRingHom, (b.lift z he).commutes⟩

private lemma killAlgebraic {B F : Type} [Field B] [Field F] [CharZero B] [Algebra B F]
    (D : Derivation B F F) {u : F} (h : IsAlgebraic B u) : D u = 0 := by
  have H := D.map_aeval (minpoly B u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at H
  exact (mul_eq_zero.mp H.symm).resolve_left
    ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval B u))

private lemma lsMap {B L : Type} [Field B] [Field L] [Algebra B L] (a : B) :
    algebraMap B (LaurentSeries L) a = HahnSeries.C (algebraMap B L a) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C]

private lemma rationalEmbedding {B F L : Type} [Field B] [Field F] [Field L]
    [Algebra B F] [Algebra B L] [CharZero L] (u : F) (hu : Transcendental B u) :
    ∃ g : adjoin B {u} →ₐ[B] LaurentSeries L,
      g (AdjoinSimple.gen B u) = HahnSeries.single 1 1 := by
  let X : LaurentSeries L := HahnSeries.single 1 1
  have hX : Transcendental L X := by
    intro h
    have H := formal_laurent_deriv X 0
    have hz : laurentDeriv X = 0 := by
      have e := (laurentDeriv (L := L)).map_aeval (minpoly L X) X
      rw [minpoly.aeval, map_zero, smul_eq_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left
        ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L X))
    unfold X at hz H
    rw [hz, HahnSeries.coeff_zero, zero_add,
      HahnSeries.coeff_single_same, Int.cast_one, one_mul] at H
    exact zero_ne_one H
  have :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := L) (A := LaurentSeries L) fun a => by
      rw [lsMap (L := L) a, lsMap (L := L) (algebraMap B L a), Algebra.algebraMap_self_apply]
  let e := Polynomial.algEquivOfTranscendental B u hu
  let f := (Polynomial.aeval (R := B) X).comp e.symm.toAlgHom
  have hf : Function.Injective f :=
    (transcendental_iff_injective.mp (hX.of_tower_top (K := B))).comp e.symm.injective
  refine ⟨IsFractionRing.liftAlgHom hf, ?_⟩
  let a : Algebra.adjoin B {u} := ⟨u, Algebra.self_mem_adjoin_singleton B u⟩
  change IsFractionRing.lift (g := f.toRingHom) hf (algebraMap _ (adjoin B {u}) a) = _
  rw [IsFractionRing.lift_algebraMap]
  change Polynomial.aeval X (e.symm a) = _
  rw [show e.symm a = Polynomial.X from Polynomial.algEquivOfTranscendental_symm_gen B u hu,
    Polynomial.aeval_X]

private lemma orderEmbedding {B F : Type} [Field B] [Field F] [CharZero B] [Algebra B F]
    (u : F) (hu : Transcendental B u) [FiniteDimensional (adjoin B {u}) F] :
    ∃ φ : F →+* LaurentSeries (AlgebraicClosure B),
      (∀ a, φ (algebraMap B F a) = HahnSeries.C (algebraMap B (AlgebraicClosure B) a)) ∧
      (φ u).order ≠ 0 := by
  obtain ⟨g, hg⟩ := rationalEmbedding (L := AlgebraicClosure B) u hu
  obtain ⟨N, hN, φ, hφ⟩ := extendFinite (F := F) g.toRingHom
  refine ⟨φ, fun a => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply B (adjoin B {u}) F, hφ, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, g.commutes]
    rw [lsMap, ramifyLS_C]
  · have H := hφ (AdjoinSimple.gen B u)
    change φ u = ramifyLS N hN (g (AdjoinSimple.gen B u)) at H
    rw [H, hg, ramifyLS_single, HahnSeries.order_single one_ne_zero, mul_one]
    exact_mod_cast hN.ne'

end Embedding

open IntermediateField

/-- Keep one transcendental element as the Laurent parameter and absorb the other basis elements into the coefficient field. -/
private lemma choosePlace {F : Type} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    (u : F) (hu : Transcendental ℂ u) :
    ∃ (B : IntermediateField ℂ F) (φ : F →+* LaurentSeries (AlgebraicClosure B)),
      (∀ a, φ (algebraMap ℂ F a) = HahnSeries.C
        (algebraMap B (AlgebraicClosure B) (algebraMap ℂ B a))) ∧ (φ u).order ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := fg_top ℂ F
  let t := insert u (s : Set F)
  have ht : adjoin ℂ t = ⊤ := top_unique (hs.symm.le.trans (adjoin.mono _ _ _ (Set.subset_insert ..)))
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ t) F := by
    rw [← isAlgebraic_adjoin_iff_top, ht, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  have hi : AlgebraicIndepOn ℂ id {u} :=
    (algebraicIndependent_singleton_iff (⟨u, rfl⟩ : ({u} : Set F))).mpr hu
  obtain ⟨v, hv, _, hb⟩ := exists_isTranscendenceBasis_between {u} t
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hi
  let j : v := ⟨u, hv rfl⟩
  let w := (Subtype.val : v → F) '' ({j}ᶜ : Set v)
  let B := adjoin ℂ w
  have hB : Transcendental B u := transcendental_adjoin_iff.mpr
    (hb.1.transcendental_adjoin (s := {j}ᶜ) (i := j) (by simp))
  have he : w ∪ {u} = Set.range (Subtype.val : v → F) := by
    ext a
    constructor
    · rintro (⟨k, _, rfl⟩ | rfl)
      · exact ⟨k, rfl⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨k, rfl⟩
      by_cases h : k = j
      · exact Or.inr (by rw [h]; rfl)
      · exact Or.inl ⟨k, h, rfl⟩
  have : FiniteDimensional (adjoin B {u}) F := by
    change Module.Finite ((adjoin (adjoin ℂ w) {u}).restrictScalars ℂ) F
    rw [adjoin_adjoin_left, he]
    have := hb.isAlgebraic_field
    apply +allowSynthFailures Algebra.finite_of_essFiniteType_of_isAlgebraic
    exact .of_comp ℂ _ _
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap ℂ B).injective
  obtain ⟨φ, hφ, ho⟩ := orderEmbedding u hB
  refine ⟨B, φ, fun a => ?_, ho⟩
  rw [IsScalarTower.algebraMap_apply ℂ B F, hφ]

section Projection
variable {F L : Type} [Field F] [Algebra ℂ F] [Field L] [Algebra F (LaurentSeries L)]

private def projected
    (hc : ∀ a, laurentDeriv (algebraMap F (LaurentSeries L) (algebraMap ℂ F a)) = 0)
    (l : Module.Dual F (LaurentSeries L)) : Derivation ℂ F F where
  toFun x := l (laurentDeriv (algebraMap F (LaurentSeries L) x))
  map_add' x y := by simp
  map_smul' c x := by
    change l (laurentDeriv (algebraMap F (LaurentSeries L) (c • x))) = _
    rw [Algebra.smul_def, map_mul, Derivation.leibniz, hc, smul_zero, add_zero,
      smul_eq_mul, ← Algebra.smul_def, map_smul, smul_eq_mul, ← Algebra.smul_def]
    rfl
  map_one_eq_zero' := by simp [Derivation.map_one_eq_zero]
  leibniz' x y := by
    change l (laurentDeriv (algebraMap F (LaurentSeries L) (x * y))) = _
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul]
    rfl

private lemma transfer {d : ℕ} (x y f : Fin d → F)
    (hr : ∀ D : Derivation ℂ F F, ∑ i, f i * form (x i) (y i) D = 0)
    (hc : ∀ a, laurentDeriv (algebraMap F (LaurentSeries L) (algebraMap ℂ F a)) = 0) :
    let φ := algebraMap F (LaurentSeries L)
    ∑ i, φ (f i) * (laurentDeriv (φ (x i)) - laurentDeriv (φ (y i)) / φ (y i)) = 0 := by
  intro φ
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro l
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hr (projected hc l))
  dsimp only [φ]
  rw [← Algebra.smul_def, map_smul, map_sub, div_eq_inv_mul, ← map_inv₀,
    ← Algebra.smul_def, map_smul]
  rfl

end Projection

private lemma residueRelation {F L : Type} [Field F] [Algebra ℂ F] [Field L]
    {d : ℕ} (x y : Fin d → F) (hy : ∀ i, y i ≠ 0) (c : Fin d → ℂ)
    (hr : ∀ D : Derivation ℂ F F, ∑ i, algebraMap ℂ F (c i) * form (x i) (y i) D = 0)
    (φ : F →+* LaurentSeries L) (g : ℂ →+* L)
    (hg : ∀ a, φ (algebraMap ℂ F a) = HahnSeries.C (g a)) :
    ∑ i, (φ (y i)).order • c i = 0 := by
  let := φ.toAlgebra
  have hc : ∀ a, laurentDeriv (φ (algebraMap ℂ F a)) = 0 := by
    intro a
    rw [hg, ← show algebraMap L (LaurentSeries L) (g a) = HahnSeries.C (g a) by
      rw [lsMap, Algebra.algebraMap_self_apply]]
    exact Derivation.map_algebraMap _ _
  have H := transfer (L := L) x y _ hr hc
  change ∑ i, φ (algebraMap ℂ F (c i)) *
    (laurentDeriv (φ (x i)) - laurentDeriv (φ (y i)) / φ (y i)) = 0 at H
  apply g.injective
  rw [map_zero, map_sum]
  have e := congrArg (fun z : LaurentSeries L => z.coeff (-1)) H
  have hlog (i : Fin d) := laurentDeriv_log_coeff_neg_one (φ (y i)) (by
    intro h
    exact hy i (φ.injective (h.trans (map_zero φ).symm)))
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero, hg, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_sub, laurentDeriv_coeff_neg_one,
    hlog,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at e
  simpa only [zsmul_eq_mul, map_mul, map_intCast, mul_comm] using e

/-- Clear denominators after projecting the constants onto the rationals. -/
private lemma integerWeights {d : ℕ} (c : Fin d → ℂ) (hc : c ≠ 0) :
    ∃ m : Fin d → ℤ, m ≠ 0 ∧ ∀ n : Fin d → ℤ, (∑ i, n i • c i) = 0 →
      ∑ i, m i * n i = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  change c j ≠ 0 at hj
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hj
  let M := ∏ i, (l (c i)).den
  have hM : (M : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => (l (c i)).den_ne_zero :
      M ≠ 0)
  have he (i : Fin d) : ∃ k : ℤ, (k : ℚ) = M * l (c i) := by
    obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem (fun i => (l (c i)).den) (Finset.mem_univ i)
    refine ⟨a * (l (c i)).num, ?_⟩
    rw [show M = _ from ha, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.den_mul_eq_num]
    ring
  choose m hm using he
  refine ⟨m, fun h => ?_, fun n hn => ?_⟩
  · have e := hm j
    rw [h, Pi.zero_apply, Int.cast_zero] at e
    exact mul_ne_zero hM hl e.symm
  · have e := congrArg l hn
    simp only [map_sum, map_zsmul, map_zero] at e
    simp only [zsmul_eq_mul] at e
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero, ← mul_zero (M : ℚ), ← e, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul, hm]
    ring

private lemma productOrder {L : Type} [Field L] {d : ℕ} (y : Fin d → LaurentSeries L)
    (hy : ∀ i, y i ≠ 0) (m : Fin d → ℤ) (s : Finset (Fin d)) :
    (∏ i ∈ s, y i ^ m i).order = ∑ i ∈ s, m i * (y i).order := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, HahnSeries.order_mul
      (zpow_ne_zero _ (hy i)) (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy j)), ih]
    congr 1
    cases m i with
    | ofNat n => simp [HahnSeries.order_pow]
    | negSucc n =>
      have h := pow_ne_zero (n + 1) (hy i)
      have e := HahnSeries.order_mul (inv_ne_zero h) h
      rw [inv_mul_cancel₀ h, HahnSeries.order_one, HahnSeries.order_pow] at e
      rw [zpow_negSucc, eq_neg_of_add_eq_zero_left e.symm, nsmul_eq_mul]
      rw [← neg_mul, show Int.negSucc n = -((↑(n + 1 : ℕ)) : ℤ) by omega]

private lemma algebraicProduct {F : Type} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    {d : ℕ} (x y : Fin d → F) (hy : ∀ i, y i ≠ 0) (c : Fin d → ℂ) (hc : c ≠ 0)
    (hr : ∀ D : Derivation ℂ F F, ∑ i, algebraMap ℂ F (c i) * form (x i) (y i) D = 0) :
    ∃ m : Fin d → ℤ, m ≠ 0 ∧ IsAlgebraic ℂ (∏ i, y i ^ m i) := by
  obtain ⟨m, hm, he⟩ := integerWeights c hc
  refine ⟨m, hm, ?_⟩
  by_contra ht
  obtain ⟨B, φ, hφ, ho⟩ := choosePlace _ ht
  have h := residueRelation x y hy c hr φ
    ((algebraMap B (AlgebraicClosure B)).comp (algebraMap ℂ B)) hφ
  apply ho
  have hn (i : Fin d) : φ (y i) ≠ 0 := fun e => hy i (φ.injective (e.trans (map_zero φ).symm))
  rw [map_prod]
  simp only [map_zpow₀]
  rw [productOrder _ hn]
  exact he _ h

private lemma laurentConstant (x : LaurentSeries ℂ) (hx : laurentDeriv x = 0) :
    ∃ c : ℂ, HahnSeries.C c = x := by
  refine ⟨x.coeff 0, ?_⟩
  ext i
  rw [HahnSeries.C_apply]
  by_cases hi : i = 0
  · rw [hi, HahnSeries.coeff_single_same]
  have h := formal_laurent_deriv x (i - 1)
  rw [hx, HahnSeries.coeff_zero, sub_add_cancel] at h
  rw [HahnSeries.coeff_single_of_ne hi]
  exact ((mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr hi)).symm

private lemma mainRelation {F : Type} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    {d : ℕ} (x y : Fin d → F) (hy : ∀ i, y i ≠ 0)
    (hinj : ∀ D : Derivation ℂ F F, (∀ i, D (y i) = 0) → D = 0)
    (φ : F →+* LaurentSeries ℂ) (hφ : ∀ a, φ (algebraMap ℂ F a) = HahnSeries.C a)
    (hd : ∀ i, laurentDeriv (φ (y i)) = φ (y i) * laurentDeriv (φ (x i)))
    (j : Fin d) (hj : laurentDeriv (φ (x j)) ≠ 0) :
    ∃ m : Fin d → ℤ, m ≠ 0 ∧ laurentDeriv (∏ i, φ (y i) ^ m i) = 0 := by
  let := φ.toAlgebra
  have hc : ∀ a, laurentDeriv (algebraMap F (LaurentSeries ℂ) (algebraMap ℂ F a)) = 0 := by
    intro a
    rw [RingHom.algebraMap_toAlgebra, hφ, ← show algebraMap ℂ (LaurentSeries ℂ) a =
        HahnSeries.C a by rw [lsMap, Algebra.algebraMap_self_apply]]
    exact Derivation.map_algebraMap _ _
  have hD (l : Module.Dual F (LaurentSeries ℂ)) (i : Fin d) :
      form (x i) (y i) (projected hc l) = 0 := by
    change l (laurentDeriv (φ (x i))) - (y i)⁻¹ * l (laurentDeriv (φ (y i))) = 0
    rw [hd, show φ (y i) * laurentDeriv (φ (x i)) =
      y i • laurentDeriv (φ (x i)) from (Algebra.smul_def ..).symm, map_smul,
      smul_eq_mul, inv_mul_cancel_left₀ (hy i), sub_self]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F hj
  have hn : projected hc l ≠ 0 := fun h => hl (Derivation.congr_fun h (x j))
  obtain ⟨f, hf, hr, hconst⟩ := constantRelation x y
    (dependentForms x y hinj _ hn (hD l))
  have hf' (i : Fin d) : laurentDeriv (φ (f i)) = 0 :=
    (Module.forall_dual_apply_eq_zero_iff F _).mp fun p => hconst _ (hD p) i
  choose c he using fun i => laurentConstant _ (hf' i)
  have he' : (fun i => algebraMap ℂ F (c i)) = f :=
    funext fun i => φ.injective ((hφ _).trans (he i))
  have hne : c ≠ 0 := by
    intro h
    apply hf
    rw [← he', h]
    ext i
    exact map_zero _
  rw [← he'] at hr
  obtain ⟨m, hm, ha⟩ := algebraicProduct x y hy c hne hr
  refine ⟨m, hm, ?_⟩
  have e : laurentDeriv (φ (∏ i, y i ^ m i)) = 0 :=
    (Module.forall_dual_apply_eq_zero_iff F _).mp fun p => killAlgebraic (projected hc p) ha
  simpa only [map_prod, map_zpow₀] using e

private lemma killExtension {K F : Type} [Field K] [Field F] [Algebra ℂ K] [Algebra ℂ F]
    [Algebra K F] [FiniteDimensional K F] (D : Derivation ℂ F F)
    (h : ∀ a, D (algebraMap K F a) = 0) : D = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let E : Derivation K F F :=
    { toFun := D
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := by
        intro a b
        change D (a • b) = a • D b
        rw [Algebra.smul_def, Derivation.leibniz, h, smul_zero, add_zero,
          smul_eq_mul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun _ _ => D.leibniz _ _ }
  exact Derivation.ext fun a => killAlgebraic E (Algebra.IsAlgebraic.isAlgebraic a)

private lemma killGenerators {A : Type} [Field A] [Algebra ℂ A] {d : ℕ} (y : Fin d → A)
    (F : Type) [Field F] [Algebra ℂ F] [Algebra (adjoin ℂ (Set.range y)) F]
    [IsScalarTower ℂ (adjoin ℂ (Set.range y)) F] [FiniteDimensional (adjoin ℂ (Set.range y)) F]
    (D : Derivation ℂ F F)
    (h : ∀ i, D (algebraMap (adjoin ℂ (Set.range y)) F
      ⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩) = 0) : D = 0 := by
  let K := adjoin ℂ (Set.range y)
  let g := algebraMap K F
  apply killExtension (K := K) D
  rintro ⟨a, ha⟩
  refine adjoin_induction ℂ (p := fun b hb => D (g ⟨b, hb⟩) = 0) ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    exact h i
  · intro c
    change D (algebraMap K F (algebraMap ℂ K c)) = 0
    rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
  · intro a b ha hb h₁ h₂
    change D (g (⟨a, ha⟩ + ⟨b, hb⟩)) = 0
    rw [map_add, map_add, h₁, h₂, zero_add]
  · intro a ha h₁
    change D (g (⟨a, ha⟩ : K)⁻¹) = 0
    rw [map_inv₀, Derivation.leibniz_inv, h₁, smul_zero]
  · intro a b ha hb h₁ h₂
    change D (g (⟨a, ha⟩ * ⟨b, hb⟩)) = 0
    rw [map_mul, Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, zero_add]

/-- Adjoin the logarithms to the field generated by the exponentials. -/
private lemma fieldRelation {d : ℕ} (x y : Fin d → LaurentSeries ℂ)
    (hy : ∀ i, y i ≠ 0) (hd : ∀ i, laurentDeriv (y i) = y i * laurentDeriv (x i))
    (j : Fin d) (hj : laurentDeriv (x j) ≠ 0)
    (ha : ∀ i, IsAlgebraic (adjoin ℂ (Set.range y)) (x i)) :
    ∃ m : Fin d → ℤ, m ≠ 0 ∧ laurentDeriv (∏ i, y i ^ m i) = 0 := by
  let K := adjoin ℂ (Set.range y)
  let F := adjoin K (Set.range x)
  have : FiniteDimensional K F := finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (ha i).isIntegral)
  let := Algebra.compHom F (algebraMap ℂ K)
  have := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := K) (A := F) fun _ => rfl
  have : Algebra.EssFiniteType ℂ K := essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range y))
  have : Algebra.EssFiniteType K F := essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range x))
  have := Algebra.EssFiniteType.comp ℂ K F
  let X : Fin d → F := fun i => ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  let Y : Fin d → F := fun i =>
    algebraMap K F ⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  let φ := F.val.toRingHom
  have hφ (a : ℂ) : φ (algebraMap ℂ F a) = HahnSeries.C a := by
    change algebraMap ℂ (LaurentSeries ℂ) a = _
    rw [lsMap, Algebra.algebraMap_self_apply]
  have hY (i : Fin d) : Y i ≠ 0 := fun h =>
    hy i ((congrArg φ h).trans (map_zero φ))
  exact mainRelation X Y hY (killGenerators y F) φ hφ hd j hj

private lemma zeroSeries (z : PowerSeries ℂ) (hz : constantCoeff z = 0)
    (h : laurentDeriv (toLS z) = 0) : z = 0 := by
  rw [laurentDeriv_toLaurent] at h
  apply derivative.ext
  · apply (show Function.Injective toLS from HahnSeries.ofPowerSeries_injective)
    rw [h, map_zero, map_zero]
  · rw [hz, map_zero]

private lemma expProduct {d : ℕ} (z : Fin d → PowerSeries ℂ)
    (hz : ∀ i, constantCoeff (z i) = 0) (m : Fin d → ℤ) (s : Finset (Fin d)) :
    toLS (formalExp (∑ i ∈ s, (m i : ℂ) • z i)) =
      ∏ i ∈ s, toLS (formalExp (z i)) ^ m i := by
  induction s using Finset.induction_on with
  | empty => simp [formalExp_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, formalExp_add, map_mul, ih,
      formalExp_zsmul_toLaurent _ _ (hz i)]
    all_goals simp [map_sum, constantCoeff_smul, hz]

/-- At least one of the independent series is transcendental over the field
generated by their formal exponentials. -/
theorem ax_schanuel_not_all_algebraic
    (d : ℕ) (hd : 1 ≤ d)
    (z : Fin d → PowerSeries ℂ)
    (hz0 : ∀ i, PowerSeries.constantCoeff (z i) = 0)
    (hz_indep : LinearIndependent ℚ z) :
    let K := IntermediateField.adjoin ℂ
      (Set.range (fun i : Fin d => MO440308.Puiseux.PowerSeries.toLaurent (formalExp (z i))))
    ¬ (∀ i : Fin d, IsAlgebraic K (MO440308.Puiseux.PowerSeries.toLaurent (z i))) := by
  intro K ha
  let j : Fin d := ⟨0, hd⟩
  let x := fun i => toLS (z i)
  let y := fun i => toLS (formalExp (z i))
  have hy (i : Fin d) : y i ≠ 0 := by
    intro h
    have e := (show Function.Injective toLS from HahnSeries.ofPowerSeries_injective)
      (h.trans (map_zero toLS).symm)
    exact one_ne_zero ((constantCoeff_formalExp _ (hz0 i)).symm.trans
      ((congrArg constantCoeff e).trans (map_zero _)))
  have he (i : Fin d) : laurentDeriv (y i) = y i * laurentDeriv (x i) := by
    unfold x y toLS
    rw [laurentDeriv_toLaurent, laurentDeriv_toLaurent, derivative_formalExp _ (hz0 i), map_mul]
  have hj : laurentDeriv (x j) ≠ 0 := fun h =>
    hz_indep.ne_zero j (zeroSeries _ (hz0 j) h)
  obtain ⟨m, hm, h⟩ := fieldRelation x y hy he j hj ha
  let w := ∑ i, (m i : ℂ) • z i
  have hw : constantCoeff w = 0 := by simp [w, map_sum, constantCoeff_smul, hz0]
  have hE : laurentDeriv (toLS (formalExp w)) = 0 := by
    rw [expProduct _ hz0]
    exact h
  have h1 : formalExp w = 1 := by
    obtain ⟨c, hc⟩ := laurentConstant _ hE
    have hC : PowerSeries.C c = formalExp w := by
      apply (show Function.Injective toLS from HahnSeries.ofPowerSeries_injective)
      rw [toLS, MO440308.Puiseux.PowerSeries.toLaurent, PowerSeries.coe_C]
      exact hc
    have hc1 := constantCoeff_formalExp w hw
    rw [← hC, constantCoeff_C] at hc1
    rw [← hC, hc1, map_one]
  have hz : ∑ i, (m i : ℚ) • z i = 0 := by
    simpa only [w, Int.cast_smul_eq_zsmul] using (formalExp_eq_one_iff w hw).mp h1
  apply hm
  funext i
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hz_indep _ hz i)

end
end MO440308.AxSchanuel


/-! Finiteness of the critical set of a Gaussian mixture (Wang, arXiv:2608.16675). -/
namespace MO440308.GaussianMain
noncomputable section
open Filter Topology Weierstrass AxSchanuel PowerSeries OMA.S_mo_440308
private abbrev L := Puiseux.PowerSeries.toLaurent (L := ℂ)
variable {p n : ℕ}

private abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

private theorem gradient (x : Fin n → E p) (y : E p)
    (hy : fderiv ℝ (gaussSum x) y = 0) (k : Fin p) :
    ∑ i, (y k - x i k) * Real.exp (-‖y - x i‖ ^ 2) = 0 := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (x i)).norm_sq.neg.exp)
  have he := congrArg (fun f : E p →L[ℝ] ℝ => f (EuclideanSpace.single k 1))
    (hd.fderiv.symm.trans hy)
  simp [innerSL_apply_apply,
    EuclideanSpace.inner_single_right] at he
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [mul_zero, Finset.mul_sum, ← he]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem positive (hn : 1 ≤ n) (x : Fin n → E p) (y : E p) :
    0 < ∑ i, Real.exp (-‖y - x i‖ ^ 2) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem bounded (hn : 1 ≤ n) (x : Fin n → E p) (y : E p)
    (hy : fderiv ℝ (gaussSum x) y = 0) : y ∈ convexHull ℝ (Set.range x) := by
  let w := fun i => Real.exp (-‖y - x i‖ ^ 2)
  have h : Finset.univ.centerMass w x = y := by
    unfold Finset.centerMass
    apply (inv_smul_eq_iff₀ (positive hn x y).ne').mpr
    ext k
    have hg := gradient x y hy k
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero, ← Finset.mul_sum] at hg
    simpa [w, mul_comm] using hg.symm
  rw [← h]
  exact Finset.univ.centerMass_mem_convexHull (fun _ _ => (Real.exp_pos _).le)
    (positive hn x y) (fun i _ => Set.mem_range_self i)

private theorem shifted (x y v : E p) :
    Real.exp (-‖y - x‖ ^ 2) = Real.exp (-‖y - v‖ ^ 2) * Real.exp (-‖v - x‖ ^ 2) *
      Real.exp (∑ k, 2 * (x k - v k) * (y k - v k)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private abbrev D (p : ℕ) := disk (fun _ : Fin p => (1 : ℝ)) (fun _ => one_pos)

private def dc (c : ℂ) : D p := ⟨MvPowerSeries.C c, mass_monomial _ 0 c⟩
private def dx (k : Fin p) : D p :=
  ⟨MvPowerSeries.X k, mass_monomial _ (Finsupp.single k 1) 1⟩
private def de (u : Fin p → ℂ) : D p :=
  ⟨expLinearPS u, (convergesOn_expLinearPS u 1 one_pos).2.congr fun a => by simp [mass]⟩

private def equations (c : Fin n → ℂ) (b u : Fin n → Fin p → ℂ) (k : Fin p) : D p :=
  ∑ i, dc (c i) * (dx k - dc (b i k)) * de (u i)

private theorem evaluate (c : Fin n → ℂ) (b u : Fin n → Fin p → ℂ) (k : Fin p)
    (a : Fin p → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    evalPS (equations c b u k).val a =
      ∑ i, c i * (a k - b i k) * Complex.exp (∑ j, u i j * a j) := by
  let φ := diskEval (ρ := fun _ => 1) (x := a) (fun _ => one_pos) (fun i => (ha i).le)
  have hc (z : ℂ) : φ (dc z) = z := by
    change evalPS (MvPowerSeries.C z) a = _
    rw [evalPS, tsum_eq_single 0]
    · simp
    · intro d hd
      simp [MvPowerSeries.coeff_C, hd]
  have hx : φ (dx k) = a k := by
    change evalPS (MvPowerSeries.X k) a = _
    rw [evalPS, tsum_eq_single (Finsupp.single k 1)]
    · simp [MvPowerSeries.X, Finsupp.single_apply]
    · intro d hd
      simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial_ne hd]
  have he (v : Fin p → ℂ) : φ (de v) = _ := evalPS_expLinearPS v a
  change φ (equations c b u k) = _
  simp only [equations, map_sum, map_mul, map_sub, hc, hx, he]

private def linear (u : Fin p → ℂ) (η : Fin p → PowerSeries ℂ) :=
  ∑ j, C (u j) * η j

private theorem substitute (c : Fin n → ℂ) (b u : Fin n → Fin p → ℂ)
    (η : Fin p → PowerSeries ℂ) (hη : ∀ k, constantCoeff (η k) = 0)
    (hf : ∀ k, MvPowerSeries.subst η (equations c b u k).val = 0) (k : Fin p) :
    η k * (∑ i, C (c i) * formalExp (linear (u i) η)) =
      ∑ i, C (c i * b i k) * formalExp (linear (u i) η) := by
  let φ := diskSubst (r := 1) one_pos hη
  have hc (z : ℂ) : φ (dc z) = C z := by
    unfold φ
    rw [diskSubst_apply]
    exact MvPowerSeries.subst_C (a := η) z
  have hx : φ (dx k) = η k := by
    unfold φ
    rw [diskSubst_apply]
    exact MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hη) k
  have he (v : Fin p → ℂ) : φ (de v) = formalExp (linear v η) := by
    unfold φ
    rw [diskSubst_apply]
    exact subst_expLinearPS v η hη
  have h : φ (equations c b u k) = 0 := (diskSubst_apply _ _ _).trans (hf k)
  simp only [equations, map_sum, map_mul, map_sub, hc, hx, he] at h
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib, ← h]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

private theorem span_zero (g : Fin n → PowerSeries ℂ) (hg : ∀ i, constantCoeff (g i) = 0)
    {v : PowerSeries ℂ} (hv : v ∈ Submodule.span ℚ (Set.range g)) :
    constantCoeff v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
  | zero => exact map_zero _
  | add x y _ _ hx hy => simp [hx, hy]
  | smul q x _ hx => rw [map_rat_smul, hx, smul_zero]

private theorem exp_span (K : IntermediateField ℂ (LaurentSeries ℂ))
    (z : Fin n → PowerSeries ℂ) (hz : ∀ i, constantCoeff (z i) = 0)
    (hk : ∀ i, L (formalExp (z i)) ∈ K)
    {v : PowerSeries ℂ} (hv : v ∈ Submodule.span ℚ (Set.range z)) :
    L (formalExp v) ∈ algebraicClosure K (LaurentSeries ℂ) := by
  let A := algebraicClosure K (LaurentSeries ℂ)
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact A.algebraMap_mem ⟨_, hk i⟩
  | zero => rw [formalExp_zero, map_one]; exact A.one_mem
  | add x y hx hy ex ey =>
    rw [formalExp_add _ _ (span_zero z hz hx) (span_zero z hz hy), map_mul]
    exact A.mul_mem ex ey
  | smul q x hx ex =>
    have h := span_zero z hz hx
    have hq : constantCoeff (q • x) = 0 := by rw [map_rat_smul, h, smul_zero]
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow q.den_pos
    apply mem_algebraicClosure_iff.mp
    have eq : (q.den : ℂ) • (q • x) = (q.num : ℂ) • x := by
      rw [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    rw [← map_pow, ← formalExp_nsmul _ _ hq, eq, formalExp_zsmul_toLaurent _ _ h]
    exact zpow_mem ex _

private theorem contradiction_curve (c : Fin n → ℂ) (hc : ∑ i, c i ≠ 0)
    (b u : Fin n → Fin p → ℂ) (η : Fin p → PowerSeries ℂ)
    (hη : ∀ k, constantCoeff (η k) = 0) (hne : ∃ k, η k ≠ 0)
    (hf : ∀ k, MvPowerSeries.subst η (equations c b u k).val = 0) : False := by
  let g := fun i => linear (u i) η
  have hg (i) : constantCoeff (g i) = 0 := by simp [g, linear, hη]
  let S := ∑ i, C (c i) * formalExp (g i)
  have hs : constantCoeff S = ∑ i, c i := by
    simp [S, constantCoeff_formalExp _ (hg _)]
  have hs' : S ≠ 0 := fun h => hc (hs.symm.trans (by rw [h, map_zero]))
  have he (k) : η k * S = ∑ i, C (c i * b i k) * formalExp (g i) :=
    substitute c b u η hη hf k
  let W := Submodule.span ℚ (Set.range g)
  have hw (i) : g i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range g)
  let d := Module.finrank ℚ W
  let B := Module.finBasis ℚ W
  let z : Fin d → PowerSeries ℂ := W.subtype ∘ B
  have hz (j) : constantCoeff (z j) = 0 := span_zero g hg (B j).property
  have hspan : Submodule.span ℚ (Set.range z) = W := by
    rw [show z = W.subtype ∘ B from rfl, Set.range_comp, Submodule.span_image,
      B.span_eq, Submodule.map_subtype_top]
  have hd : 1 ≤ d := by
    by_contra h
    have hzero (i) : g i = 0 := by
      have hi := hw i
      have hr : Set.range z = ∅ := by
        ext v
        simp only [Set.mem_range, Set.notMem_empty, iff_false]
        rintro ⟨j, _⟩
        exact h (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt j.isLt))
      rw [← hspan, hr, Submodule.span_empty] at hi
      exact hi
    obtain ⟨k, hk⟩ := hne
    have h := he k
    simp only [hzero, formalExp_zero, mul_one, ← map_sum] at h
    have h0 := congrArg constantCoeff h
    rw [map_mul, hη, zero_mul, constantCoeff_C] at h0
    rw [← h0, map_zero] at h
    exact (mul_ne_zero hk hs') h
  apply ax_schanuel_not_all_algebraic d hd z hz (B.linearIndependent.map' W.subtype
    (LinearMap.ker_eq_bot.mpr W.subtype_injective))
  let K := IntermediateField.adjoin ℂ (Set.range fun j => L (formalExp (z j)))
  let A := algebraicClosure K (LaurentSeries ℂ)
  have ha (i) : L (formalExp (g i)) ∈ A :=
    exp_span K z hz (fun j => IntermediateField.subset_adjoin _ _ (Set.mem_range_self j))
      (hspan.symm ▸ hw i)
  have hC (a : ℂ) : L (C a) ∈ A := by
    rw [L, Puiseux.PowerSeries.toLaurent, PowerSeries.coe_C]
    have h : algebraMap ℂ (LaurentSeries ℂ) a = HahnSeries.C a := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C,
        Algebra.algebraMap_self_apply]
    rw [← h]
    exact A.algebraMap_mem (algebraMap ℂ K a)
  have hsum (f : Fin n → ℂ) : L (∑ i, C (f i) * formalExp (g i)) ∈ A := by
    rw [map_sum]
    exact A.sum_mem fun i _ => by rw [map_mul]; exact A.mul_mem (hC _) (ha _)
  have heta (k) : L (η k) ∈ A := by
    have hls : L S ≠ 0 := (map_ne_zero_iff L HahnSeries.ofPowerSeries_injective).mpr hs'
    rw [← mul_div_cancel_right₀ (L (η k)) hls, ← map_mul, he]
    exact A.div_mem (hsum fun i => c i * b i k) (hsum c)
  have hlin {v : PowerSeries ℂ} (hv : v ∈ W) : L v ∈ A := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      unfold g linear
      rw [map_sum]
      exact A.sum_mem fun k _ => by rw [map_mul]; exact A.mul_mem (hC _) (heta _)
    | zero => rw [map_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | smul q x _ hx =>
      rw [map_rat_smul, Rat.smul_def]
      exact A.mul_mem (SubfieldClass.ratCast_mem A q) hx
  intro j
  exact mem_algebraicClosure_iff.mp (hlin (B j).property)

/-- A nonempty finite mixture of equal-width isotropic Gaussians has finitely many
critical points. -/
theorem gaussian_crit_finite : OMA.R_mo_440308_R1.H1 := by
  intro p n hn x
  by_contra hinf
  let T := {y | fderiv ℝ (gaussSum x) y = 0}
  have hi : T.Infinite := hinf
  obtain ⟨v, _, hv⟩ := hi.exists_accPt_of_subset_isCompact
    ((Set.finite_range x).isCompact_convexHull ℝ) (fun y hy => bounded hn x y hy)
  have hv' : v ∈ closure (T \ {v}) :=
    mem_closure_iff_nhdsWithin_neBot.mpr (accPt_principal_iff_nhdsWithin.mp hv)
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp hv'
  let a := fun m k => ((y m k - v k : ℝ) : ℂ)
  have ha : Tendsto a atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    have h : Continuous (fun z : E p => ((z k - v k : ℝ) : ℂ)) := by fun_prop
    simpa [Function.comp_def, a] using (h.tendsto v).comp ht
  obtain ⟨N, hN⟩ := small_tail ha one_pos
  let c := fun i => ((Real.exp (-‖v - x i‖ ^ 2) : ℝ) : ℂ)
  let b := fun i k => ((x i k - v k : ℝ) : ℂ)
  let u := fun i k => ((2 * (x i k - v k) : ℝ) : ℂ)
  have hc : ∑ i, c i ≠ 0 := by
    unfold c
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (positive hn x v).ne'
  have he (m k) : evalPS (equations c b u k).val (a (m + N)) = 0 := by
    rw [evaluate _ _ _ _ _ (hN m)]
    let t := y (m + N)
    have hg := gradient x t (hy (m + N)).1 k
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-‖t - v‖ ^ 2)).ne')
    rw [mul_zero, Finset.mul_sum, ← Complex.ofReal_zero, ← hg, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shifted (x i) t v]
    simp only [c, a, b, u, t, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_exp, Complex.ofReal_sub]
    ring
  obtain ⟨η, hη, hne, hf⟩ := exists_formal_curve_of_accPt p p
    (fun k => (equations c b u k).val) 1 (fun k => disk_converges one_pos _)
    ⟨fun m => a (m + N), fun m h => (hy (m + N)).2 (show y (m + N) = v by
      ext k
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (congrFun h k))),
      hN, ha.comp (tendsto_add_atTop_nat N), he⟩
  exact contradiction_curve c hc b u η hη hne hf

end
end MO440308.GaussianMain

theorem OMA.solution : OMA.R_mo_440308_R1.H1 :=
  MO440308.GaussianMain.gaussian_crit_finite
