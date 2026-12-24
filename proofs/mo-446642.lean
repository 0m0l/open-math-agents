import OMAStatements.S_mo_446642
import Mathlib

open scoped BigOperators
open OMA.S_mo_446642

namespace OMA.Mo446642

private def cone (b : Bool) (x : ℤ) : ℤ :=
  if b then (if x < 0 then -1 else 0) else (if 0 ≤ x then 1 else 0)

private def delta (x : ℤ) : ℤ := if x = 0 then 1 else 0

private theorem cone_sub (b : Bool) (x : ℤ) :
    cone b x - cone b (x - 1) = delta x := by
  cases b <;> simp only [cone, delta, Bool.false_eq_true, if_false, if_true]
  all_goals split_ifs <;> omega

private theorem cone_prod {ι : Type*} (L : List ι) (σ : ι → Bool) (v : ι → ℤ) :
    (L.map (fun i => cone (σ i) (v i))).prod =
      if ∀ i ∈ L, if σ i then v i < 0 else 0 ≤ v i
      then (-1 : ℤ) ^ L.countP σ else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases ht : ∀ j ∈ L, if σ j then v j < 0 else 0 ≤ v j
    <;> cases h : σ i <;> by_cases hp : v i < 0
    <;> simp [cone, pow_succ, ht, hp, show (0 ≤ v i) ↔ ¬ v i < 0 by omega, neg_mul]

private theorem delta_prod {ι : Type*} (L : List ι) (v : ι → ℤ) :
    (L.map (fun i => delta (v i))).prod = if ∀ i ∈ L, v i = 0 then 1 else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.mem_cons, forall_eq_or_imp, delta]
    by_cases h : v i = 0 <;> by_cases h' : ∀ j ∈ L, v j = 0 <;> simp [h, h']

private theorem fold_cone {ι S V : Type*} (ev : V → S → ℤ) (D : V → ι → V)
    (step : ι → S → S) (v : S → ι → ℤ) (σ : ι → Bool)
    (hd : ∀ F i x, ev (D F i) x = ev F x - ev F (step i x))
    (hv : ∀ i x, v (step i x) i = v x i - 1)
    (hrest : ∀ i j x, j ≠ i → v (step i x) j = v x j)
    (L : List ι) (hL : L.Nodup) (F : V) (q : S → ℤ)
    (hq : ∀ i ∈ L, ∀ x, q (step i x) = q x)
    (hF : ∀ x, ev F x = q x * (L.map (fun i => cone (σ i) (v x i))).prod) :
    ∀ x, ev (L.foldl D F) x = q x * (L.map (fun i => delta (v x i))).prod := by
  induction L generalizing F q with
  | nil => simpa using hF
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    have hr (x : S) :
        (L.map (fun j => cone (σ j) (v (step i x) j))).prod =
        (L.map (fun j => cone (σ j) (v x j))).prod := by
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [hrest i j x (by rintro rfl; exact hi hj)]
    have hnext (x : S) : ev (D F i) x =
        (q x * delta (v x i)) * (L.map (fun j => cone (σ j) (v x j))).prod := by
      rw [hd, hF, hF, hq i (by simp)]
      simp only [List.map_cons, List.prod_cons]
      rw [hv, hr]
      rw [← cone_sub (σ i) (v x i)]
      ring
    intro x
    rw [List.foldl_cons, ih hL (D F i) (fun x => q x * delta (v x i)) _ hnext,
      List.map_cons, List.prod_cons, mul_assoc]
    intro j hj y
    rw [hq j (by simp [hj]), hrest j i y (by rintro rfl; exact hi hj)]

private theorem sum_shift {n : ℕ} (a α : Fin n → ℤ) (i : Fin n) :
    (∑ j, a j * Function.update α i (α i - 1) j) = (∑ j, a j * α j) - a i := by
  have he : (∑ j ∈ Finset.univ.erase i, a j * Function.update α i (α i - 1) j) =
      (∑ j ∈ Finset.univ.erase i, a j * α j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, he]
  ring

private theorem multi_inv {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ)
    (σ : Fin n → Bool) :
    mulDenomMulti A (seriesMulti A c σ) = monomialZMulti (fun r => -c r) := by
  let L := List.finRange n
  let q (x : (Fin k → ℤ) × (Fin n → ℤ)) : ℤ :=
    if ∀ r, x.1 r = linFormMulti A x.2 r - c r then 1 else 0
  let step (j : Fin n) (x : (Fin k → ℤ) × (Fin n → ℤ)) :=
    ((fun r => x.1 r - A r j), Function.update x.2 j (x.2 j - 1))
  have hq (j : Fin n) (x : (Fin k → ℤ) × (Fin n → ℤ)) : q (step j x) = q x := by
    dsimp [q, step, linFormMulti]
    congr 1
    apply propext
    simp only [sum_shift]
    constructor <;> intro h r <;> specialize h r <;> linarith
  have h := fold_cone (fun F (x : (Fin k → ℤ) × (Fin n → ℤ)) => F x.1 x.2)
    (fun F j => mulOneSubMulti A j F) step Prod.snd σ
    (by intros; rfl) (by intros; simp [step])
    (by intros i j x h; exact Function.update_of_ne h ..)
    L (List.nodup_finRange _) (seriesMulti A c σ) q
    (fun j _ x => hq j x) (by
      intro x
      rw [cone_prod]
      simp only [L, List.mem_finRange, true_implies]
      change (if _ ∧ _ then _ else _) = _
      dsimp [q]
      split_ifs <;> simp_all)
  funext m α
  rw [mulDenomMulti]
  change ((List.finRange n).foldl (fun F j => mulOneSubMulti A j F) (seriesMulti A c σ)) m α = _
  rw [show _ = q (m, α) * ((L.map fun j => delta (α j))).prod from h (m, α),
    delta_prod]
  simp only [L, List.mem_finRange, true_implies, q, monomialZMulti]
  by_cases ha : ∀ j, α j = 0
  · have hh (r : Fin k) : linFormMulti A α r = 0 := by simp [linFormMulti, ha]
    simp [ha, hh]
  · simp [ha]

private abbrev Point (s t : ℕ) := ℤ × (Fin s → ℤ) × (Fin t → ℤ)
private abbrev Series (s t : ℕ) := ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ

private def coeff {s t : ℕ} (F : Series s t) (x : Point s t) : ℤ :=
  F x.1 x.2.1 x.2.2

private def xstep {s t : ℕ} (a : Fin s → ℕ) (i : Fin s) (x : Point s t) : Point s t :=
  (x.1 - a i, Function.update x.2.1 i (x.2.1 i - 1), x.2.2)

private def ystep {s t : ℕ} (b : Fin t → ℕ) (j : Fin t) (x : Point s t) : Point s t :=
  (x.1 + b j, x.2.1, Function.update x.2.2 j (x.2.2 j - 1))

private theorem xy_inv {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (σ : Fin s → Bool) (τ : Fin t → Bool) (F : Series s t)
    (hF : ∀ n α β, F n α β =
      if n = linForm a b α β - c ∧
        (∀ i, if σ i then α i < 0 else 0 ≤ α i) ∧
        (∀ j, if τ j then β j < 0 else 0 ≤ β j)
      then (-1 : ℤ) ^ ((List.finRange s).countP σ) *
        (-1 : ℤ) ^ ((List.finRange t).countP τ) else 0) :
    mulDenom a b F = monomialZ (-c) := by
  let L := List.finRange s
  let M := List.finRange t
  let q (x : Point s t) : ℤ := if x.1 = linForm a b x.2.1 x.2.2 - c then 1 else 0
  have hx (i : Fin s) (x : Point s t) : q (xstep a i x) = q x := by
    dsimp [q, xstep, linForm]
    congr 1
    apply propext
    rw [sum_shift]
    constructor <;> intro h <;> omega
  have hy (j : Fin t) (x : Point s t) : q (ystep b j x) = q x := by
    dsimp [q, ystep, linForm]
    congr 1
    apply propext
    rw [sum_shift]
    constructor <;> intro h <;> omega
  have fx := fold_cone coeff (fun F i => mulOneSubX a i F) (xstep a) (fun x => x.2.1) σ
    (by intros; rfl) (by intros; simp [xstep])
    (by intros; apply Function.update_of_ne; assumption)
    L (List.nodup_finRange _) F
    (fun x => q x * ((M.map fun j => cone (τ j) (x.2.2 j)).prod))
    (by intro i _ x; rw [hx]; rfl) (by
      intro x
      rw [cone_prod, cone_prod]
      simp only [L, M, List.mem_finRange, true_implies, q, coeff, hF]
      split_ifs <;> simp_all [mul_comm])
  have fy := fold_cone coeff (fun F j => mulOneSubY b j F) (ystep b) (fun x => x.2.2) τ
    (by intros; rfl) (by intros; simp [ystep])
    (by intros; apply Function.update_of_ne; assumption)
    M (List.nodup_finRange _) (L.foldl (fun F i => mulOneSubX a i F) F)
    (fun x => q x * ((L.map fun i => delta (x.2.1 i)).prod))
    (by intro j _ x; rw [hy]; rfl)
    (by intro x; rw [fx]; ac_rfl)
  funext n α β
  change coeff (M.foldl (fun F j => mulOneSubY b j F)
    (L.foldl (fun F i => mulOneSubX a i F) F)) (n, α, β) = _
  rw [fy, delta_prod, delta_prod]
  simp only [L, M, List.mem_finRange, true_implies, q, monomialZ]
  by_cases ha : ∀ i, α i = 0 <;> by_cases hb : ∀ j, β j = 0
  all_goals simp [ha, hb, linForm]

private theorem ann_inv {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesAnn a b c) = monomialZ (-c) := by
  apply xy_inv a b c (fun _ => false) (fun _ => false)
  simp [seriesAnn, List.countP_false]

private theorem zero_inv {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesZero a b c) = monomialZ (-c) := by
  apply xy_inv a b c (fun _ => false) (fun _ => true)
  simp [seriesZero, List.countP_false, List.countP_true]

private theorem infty_inv {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesInfty a b c) = monomialZ (-c) := by
  apply xy_inv a b c (fun _ => true) (fun _ => false)
  simp [seriesInfty, List.countP_false, List.countP_true]

private theorem zero_bound {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c n : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ)
    (hn : n < (∑ j, (b j : ℤ)) - c) : seriesZero a b c n α β = 0 := by
  unfold seriesZero
  split_ifs with h <;> try rfl
  obtain ⟨he, ha, hb⟩ := h
  have ha' : 0 ≤ ∑ i, (a i : ℤ) * α i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (ha i)
  have hb' : (∑ j, (b j : ℤ) * β j) ≤ -(∑ j, (b j : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa using mul_le_mul_of_nonneg_left (show β j ≤ -1 by have := hb j; omega)
      (show (0 : ℤ) ≤ b j by positivity)
  unfold linForm at he
  omega

private theorem infty_bound {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c n : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ)
    (hn : -(∑ i, (a i : ℤ)) - c < n) : seriesInfty a b c n α β = 0 := by
  unfold seriesInfty
  split_ifs with h <;> try rfl
  obtain ⟨he, ha, hb⟩ := h
  have ha' : (∑ i, (a i : ℤ) * α i) ≤ -(∑ i, (a i : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (show α i ≤ -1 by have := ha i; omega)
      (show (0 : ℤ) ≤ a i by positivity)
  have hb' : 0 ≤ ∑ j, (b j : ℤ) * β j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hb j)
  unfold linForm at he
  omega

private theorem descend {S : Type*} (d f : S → ℤ) (step : S → S)
    (hd : ∀ x, d (step x) < d x) (hf : ∀ x, f x = f (step x))
    (N : ℤ) (hN : ∀ x, d x < N → f x = 0) : ∀ x, f x = 0 := by
  have h (m : ℕ) : ∀ x, d x < N + (m : ℤ) → f x = 0 := by
    induction m with
    | zero => simpa using hN
    | succ m ih =>
      intro x hx
      rw [hf]
      apply ih
      have := hd x
      omega
  intro x
  apply h ((d x - N + 1).toNat)
  omega

private def Bounded {S V : Type*} (ev : V → S → ℤ) (d : S → ℤ) (F : V) : Prop :=
  ∃ N : ℤ, ∀ x, d x < N → ev F x = 0

private theorem bounded_diff {S V : Type*} (ev : V → S → ℤ) (d : S → ℤ)
    (step : S → S) (k : ℤ) (F G : V)
    (hd : ∀ x, ev G x = ev F x - ev F (step x))
    (hs : ∀ x, d (step x) = d x + k)
    (hF : Bounded ev d F) : Bounded ev d G := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨N - max k 0, fun x hx => ?_⟩
  have h₀ := le_max_right k 0
  have hi := le_max_left k 0
  rw [hd, hN x (by omega), hN (step x) (by rw [hs]; omega), sub_zero]

private theorem fold_inj {ι S V : Type*} (ev : V → S → ℤ) (D : V → ι → V)
    (d : S → ℤ) (step back : ι → S → S) (k : ι → ℤ)
    (hd : ∀ F i x, ev (D F i) x = ev F x - ev F (step i x))
    (hback : ∀ i x, step i (back i x) = x)
    (hstep : ∀ i x, d (step i x) = d x + k i) (hk : ∀ i, k i ≠ 0)
    (ext : ∀ F G, (∀ x, ev F x = ev G x) → F = G)
    (L : List ι) (F G : V) (hF : Bounded ev d F) (hG : Bounded ev d G)
    (he : L.foldl D F = L.foldl D G) : F = G := by
  induction L generalizing F G with
  | nil => exact he
  | cons i L ih =>
    have he' : D F i = D G i := ih (D F i) (D G i)
      (bounded_diff ev d (step i) (k i) F _ (hd F i) (hstep i) hF)
      (bounded_diff ev d (step i) (k i) G _ (hd G i) (hstep i) hG) he
    let f (x : S) := ev F x - ev G x
    have hf (x : S) : f x = f (step i x) := by
      have h := congrArg (fun H => ev H x) he'
      change ev (D F i) x = ev (D G i) x at h
      rw [hd, hd] at h
      dsimp [f]
      omega
    obtain ⟨NF, hNF⟩ := hF
    obtain ⟨NG, hNG⟩ := hG
    have hn (x : S) (hx : d x < min NF NG) : f x = 0 := by
      dsimp only [f]
      rw [hNF x (lt_of_lt_of_le hx (min_le_left ..)),
        hNG x (lt_of_lt_of_le hx (min_le_right ..)), sub_zero]
    have hz : ∀ x, f x = 0 := by
      by_cases hi : k i < 0
      · exact descend d f (step i) (fun x => by rw [hstep]; omega) hf _ hn
      · apply descend d f (back i) _ _ _ hn
        · intro x
          have h := hstep i (back i x)
          rw [hback] at h
          have := hk i
          omega
        · intro x
          simpa only [hback] using (hf (back i x)).symm
    exact ext F G fun x => sub_eq_zero.mp (hz x)

private theorem denom_inj {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ε : ℤ) (hε : ε ≠ 0)
    (F G : Series s t)
    (hF : Bounded coeff (fun x => ε * x.1) F)
    (hG : Bounded coeff (fun x => ε * x.1) G)
    (he : mulDenom a b F = mulDenom a b G) : F = G := by
  let d (x : Point s t) := ε * x.1
  let DX (F : Series s t) (i : Fin s) := mulOneSubX a i F
  let DY (F : Series s t) (j : Fin t) := mulOneSubY b j F
  have ext (F G : Series s t) (h : ∀ x, coeff F x = coeff G x) : F = G := by
    funext n α β
    exact h (n, α, β)
  have dx (F : Series s t) (i : Fin s) (x : Point s t) :
      coeff (DX F i) x = coeff F x - coeff F (xstep a i x) := rfl
  have sx (i : Fin s) (x : Point s t) :
      d (xstep a i x) = d x + ε * -(a i : ℤ) := by
    dsimp [d, xstep]
    ring
  have H (F : Series s t) (hF : Bounded coeff d F) :
      Bounded coeff d ((List.finRange s).foldl DX F) := by
    generalize List.finRange s = L
    induction L generalizing F with
    | nil => exact hF
    | cons i L ih =>
      exact ih _ (bounded_diff coeff d (xstep a i) _ F _ (dx F i) (sx i) hF)
  refine fold_inj coeff DX d (xstep a)
    (fun i x => (x.1 + a i, Function.update x.2.1 i (x.2.1 i + 1), x.2.2))
    (fun i => ε * -(a i : ℤ)) dx ?_ sx
    (fun i => mul_ne_zero hε (neg_ne_zero.mpr (by exact_mod_cast (ha i).ne')))
    ext (List.finRange s) F G hF hG ?_
  · intro i x
    simp [xstep, Function.update_idem]
  · refine fold_inj coeff DY d (ystep b)
      (fun j x => (x.1 - b j, x.2.1, Function.update x.2.2 j (x.2.2 j + 1)))
      (fun j => ε * (b j : ℤ)) (by intros; rfl) ?_ ?_
      (fun j => mul_ne_zero hε (by exact_mod_cast (hb j).ne')) ext
      (List.finRange t) _ _ (H F hF) (H G hG) he
    · intro j x
      simp [ystep, Function.update_idem]
    · intro j x
      dsimp [d, ystep]
      ring

private theorem residues {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (hs : 0 < s) :
      (∀ α β, seriesAnn a b c 0 α β = hilbMc a b c α β) ∧
      (∀ α β, resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β) ∧
      (∀ α β, resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β) ∧
      (c < ∑ j : Fin t, (b j : ℤ) →
        ∀ α β, resZero (seriesZero a b c) α β = 0 ∧ hilbHt a b c α β = 0) ∧
      (-(∑ i : Fin s, (a i : ℤ)) < c →
        ∀ α β, resInfty (seriesInfty a b c) α β = 0 ∧ hilbHs a b c α β = 0) ∧
      ((∀ α β, resZero (seriesZero a b c) α β = 0 ∧ resInfty (seriesInfty a b c) α β = 0) ↔
        (∀ α β, hilbHt a b c α β = 0 ∧ hilbHs a b c α β = 0)) := by
  have h (z : ℤ) : 0 = z - c ↔ z = c := by omega
  have hp : (-1 : ℤ) ^ s = (-1 : ℤ) ^ (s - 1) * (-1) := by
    conv_lhs => rw [show s = s - 1 + 1 by omega, pow_succ]
  have z (α : Fin s → ℤ) (β : Fin t → ℤ) :
      resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β := by
    simp only [resZero, seriesZero, hilbHt, h]
    split_ifs <;> simp
  have w (α : Fin s → ℤ) (β : Fin t → ℤ) :
      resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β := by
    simp only [resInfty, seriesInfty, hilbHs, h]
    split_ifs <;> simp [hp]
  have z' (α : Fin s → ℤ) (β : Fin t → ℤ) :
      resZero (seriesZero a b c) α β = 0 ↔ hilbHt a b c α β = 0 := by
    rw [z]
    simp
  have w' (α : Fin s → ℤ) (β : Fin t → ℤ) :
      resInfty (seriesInfty a b c) α β = 0 ↔ hilbHs a b c α β = 0 := by
    rw [w]
    simp
  refine ⟨?_, z, w, ?_, ?_, ?_⟩
  · intro α β
    simp only [seriesAnn, hilbMc, h]
  · intro hc α β
    have hz : resZero (seriesZero a b c) α β = 0 :=
      zero_bound a b c 0 α β (by omega)
    exact ⟨hz, (z' α β).mp hz⟩
  · intro hc α β
    have hw : resInfty (seriesInfty a b c) α β = 0 := by
      rw [resInfty, infty_bound a b c 0 α β (by omega), neg_zero]
    exact ⟨hw, (w' α β).mp hw⟩
  · simp only [z', w']

end OMA.Mo446642

open OMA.Mo446642

theorem OMA.solution : type_of% @OMA.S_mo_446642.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t a b c
    exact ⟨ann_inv a b c, zero_inv a b c, infty_inv a b c⟩
  · intro s t a b c ha hb
    refine ⟨zero_bound a b c, ?_, infty_bound a b c, ?_⟩
    · intro F ⟨N, hN⟩ he
      refine denom_inj a b ha hb 1 one_ne_zero F _ ?_ ?_ (he.trans (zero_inv a b c).symm)
      · exact ⟨N, fun x hx => hN _ (by simpa using hx) _ _⟩
      · exact ⟨(∑ j, (b j : ℤ)) - c, fun x hx =>
          zero_bound a b c _ _ _ (by simpa using hx)⟩
    · intro F ⟨N, hN⟩ he
      refine denom_inj a b ha hb (-1) (by decide) F _ ?_ ?_ (he.trans (infty_inv a b c).symm)
      · exact ⟨-N, fun x hx => hN _ (by simp at hx; omega) _ _⟩
      · exact ⟨(∑ i, (a i : ℤ)) + c, fun x hx =>
          infty_bound a b c _ _ _ (by simp at hx; omega)⟩
  · intro s t a b c hs
    exact residues a b c hs
  · intro k n A c σ
    refine ⟨multi_inv A c σ, fun α => ?_⟩
    have h (r : Fin k) : 0 = linFormMulti A α r - c r ↔ linFormMulti A α r = c r := by
      omega
    simp only [seriesMulti, hilbConeMulti, h]
    split_ifs <;> simp
