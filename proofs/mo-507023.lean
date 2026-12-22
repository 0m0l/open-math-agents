import OMAStatements.S_mo_507023
import Mathlib

namespace OMA.W207c

open OMA.S_mo_507023 Classical

variable {m n : ℕ}

def xn (x : Word 2 m) (k : ℕ) : Fin 2 := if h : k < m then x ⟨k, h⟩ else 0

def sx (x : Word 2 m) (y : Word 2 n) (k : ℕ) : Fin 2 :=
  if h : k < m then x ⟨k, h⟩ else if h2 : k - m < n then y ⟨k - m, h2⟩ else 0

lemma context_eq (x : Word 2 m) (y : Word 2 n) :
    ∀ i ≤ n, ∀ r : Fin m, context x y i r = sx x y (r.val + i) := by
  intro i
  induction i with
  | zero => intro _ r; simp [context, sx, r.isLt]
  | succ i ih =>
    intro hi r
    have hin : i < n := by omega
    simp only [context, hin, dite_true, shift]
    split_ifs with h1
    · rw [ih (by omega)]; congr 1; simp; omega
    · simp only [sx]
      have : ¬ (r.val + (i + 1) < m) := by omega
      rw [dif_neg this, dif_pos (by omega)]
      congr 2; omega

def Per (x : Word 2 m) (n p : ℕ) : Prop := ∀ k, n ≤ k → k + n < m → xn x k = xn x (k + p)

lemma collide (x : Word 2 m) (y : Word 2 n) (i j : Fin n) (hij : i < j)
    (h : context x y i = context x y j) : Per x n (j.val - i.val) := by
  intro k hk hkm
  have h1 := congrFun h ⟨k - i.val, by omega⟩
  rw [context_eq x y _ (by omega), context_eq x y _ (by omega)] at h1
  simp only [sx] at h1
  rw [dif_pos (by omega), dif_pos (by omega)] at h1
  simp only [xn]
  rw [dif_pos (by omega), dif_pos (by omega)]
  convert h1 using 3 <;> omega


lemma per_inj (x x' : Word 2 m) (p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ n) (hm : 2 * n ≤ m)
    (hx : Per x n p) (hx' : Per x' n p)
    (h1 : ∀ k, k < n + p → xn x k = xn x' k)
    (h2 : ∀ k, m - n + p ≤ k → xn x k = xn x' k) : x = x' := by
  have key : ∀ r, xn x r = xn x' r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      by_cases ha : r < n + p
      · exact h1 r ha
      by_cases hb : m - n + p ≤ r
      · exact h2 r hb
      have e1 := hx (r - p) (by omega) (by omega)
      have e2 := hx' (r - p) (by omega) (by omega)
      rw [show r - p + p = r by omega] at e1 e2
      rw [← e1, ← e2]
      exact ih _ (by omega)
  funext k
  have := key k.val
  simpa [xn, k.isLt] using this

lemma card_per (p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ n) (hm : 2 * n ≤ m) :
    (Finset.univ.filter (fun x : Word 2 m => Per x n p)).card ≤ 4 ^ n := by
  classical
  let F : Word 2 m → (Fin (n + p) → Fin 2) × (Fin (n - p) → Fin 2) :=
    fun x => (fun k => xn x k.val, fun k => xn x (m - n + p + k.val))
  have hinj : Set.InjOn F (Finset.univ.filter (fun x : Word 2 m => Per x n p) : Set (Word 2 m)) := by
    intro x hx x' hx' hF
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    have hF1 := congrArg Prod.fst hF
    have hF2 := congrArg Prod.snd hF
    refine per_inj x x' p hp1 hp hm hx hx' (fun k hk => congrFun hF1 ⟨k, hk⟩) (fun k hk => ?_)
    by_cases hkm : k < m
    · have := congrFun hF2 ⟨k - (m - n + p), by omega⟩
      simp only [F] at this
      rwa [show m - n + p + (k - (m - n + p)) = k by omega] at this
    · simp [xn, hkm]
  have := Finset.card_le_card_of_injOn F (fun _ _ => Finset.mem_univ _) hinj
  refine this.trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, show n + p + (n - p) = 2 * n by omega, pow_mul]
  norm_num

def good (x : Word 2 m) (n : ℕ) : Prop :=
  ∀ y : Word 2 n, Function.Injective (fun i : Fin n => context x y i)

lemma bad_sub (hm : 2 * n ≤ m) :
    Finset.univ.filter (fun x : Word 2 m => ¬ good x n) ⊆
      (Finset.Ico 1 n).biUnion (fun p => Finset.univ.filter (fun x : Word 2 m => Per x n p)) := by
  classical
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, Function.Injective,
    not_forall] at hx
  obtain ⟨y, i, j, hij, hne⟩ := hx
  simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext (by omega)) : i.val ≠ j.val) with h | h
  · exact ⟨j.val - i.val, ⟨by omega, by omega⟩, collide x y i j h hij⟩
  · exact ⟨i.val - j.val, ⟨by omega, by omega⟩, collide x y j i h hij.symm⟩

lemma card_bad (hm : 2 * n ≤ m) :
    (Finset.univ.filter (fun x : Word 2 m => ¬ good x n)).card ≤ n * 4 ^ n := by
  classical
  refine (Finset.card_le_card (bad_sub hm)).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ p ∈ Finset.Ico 1 n, (Finset.univ.filter (fun x : Word 2 m => Per x n p)).card
      ≤ ∑ p ∈ Finset.Ico 1 n, 4 ^ n := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_Ico] at hp
        exact card_per p (by omega) (by omega) hm
    _ ≤ n * 4 ^ n := by simp


def w (m : ℕ) (i : Fin n) : Word 2 m := fun r => if r.val = i.val then 1 else 0

lemma w_inj (hnm : n ≤ m) : Function.Injective (fun i : Fin n => w m i) := by
  intro i j h
  have := congrFun h ⟨i.val, by omega⟩
  simp only [w, if_true] at this
  by_contra hne
  rw [if_neg (fun h' => hne (Fin.ext h'))] at this
  exact absurd this (by decide)

noncomputable def cx (x : Word 2 m) (y : Word 2 n) (i : Fin n) : Word 2 m :=
  if good x n then context x y i else w m i

lemma cx_inj (hnm : n ≤ m) (x : Word 2 m) (y : Word 2 n) : Function.Injective (cx x y) := by
  by_cases hg : good x n
  · intro i j h
    simp only [cx, if_pos hg] at h
    exact hg y h
  · intro i j h
    simp only [cx, if_neg hg] at h
    exact w_inj hnm h

def cons (f : Word 2 m → Fin 2) (x : Word 2 m) (y : Word 2 n) : Prop := ∀ i, f (cx x y i) = y i

lemma ctx_agree (f : Word 2 m → Fin 2) (x : Word 2 m) (hg : good x n) (y y' : Word 2 n)
    (hy : cons f x y) (hy' : cons f x y') : ∀ i ≤ n, context x y i = context x y' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hin : i < n := by omega
    have e1 := hy ⟨i, hin⟩
    have e2 := hy' ⟨i, hin⟩
    simp only [cx, if_pos hg] at e1 e2
    simp only [context, dif_pos hin]
    rw [← e1, ← e2, ih (by omega)]

lemma cons_unique (f : Word 2 m → Fin 2) (x : Word 2 m) (y y' : Word 2 n)
    (hy : cons f x y) (hy' : cons f x y') : y = y' := by
  funext i
  rw [← hy i, ← hy' i]
  by_cases hg : good x n
  · simp only [cx, if_pos hg]
    rw [ctx_agree f x hg y y' hy hy' i (by omega)]
  · simp only [cx, if_neg hg]

def ctx (f : Word 2 m → Fin 2) (x : Word 2 m) : ℕ → Word 2 m
  | 0 => x
  | i + 1 => shift (ctx f x i) (f (ctx f x i))

lemma cons_exists (f : Word 2 m → Fin 2) (x : Word 2 m) : ∃ y : Word 2 n, cons f x y := by
  by_cases hg : good x n
  · let y : Word 2 n := fun i => f (ctx f x i)
    have key : ∀ i ≤ n, context x y i = ctx f x i := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hin : i < n := by omega
        simp only [context, dif_pos hin, ctx]
        rw [ih (by omega)]
    refine ⟨y, fun i => ?_⟩
    simp only [cx, if_pos hg]
    rw [key i (by omega)]
  · refine ⟨fun i => f (w m i), fun i => ?_⟩
    simp only [cx, if_neg hg]


section count
variable {α : Type} [Fintype α] [DecidableEq α]

def dd (c : Fin n → α) (z : Fin n → Fin 2) (a : α) : Fin 2 :=
  ∑ i, if c i = a then z i else 0

lemma dd_apply (c : Fin n → α) (hc : Function.Injective c) (z : Fin n → Fin 2) (j : Fin n) :
    dd c z (c j) = z j := by
  unfold dd
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg (fun h => hij (hc h))]
  · simp

lemma card_S_eq (c : Fin n → α) (hc : Function.Injective c) (z : Fin n → Fin 2) :
    (Finset.univ.filter (fun f : α → Fin 2 => ∀ i, f (c i) = z i)).card =
      (Finset.univ.filter (fun f : α → Fin 2 => ∀ i, f (c i) = 0)).card := by
  refine Finset.card_nbij' (fun f => f - dd c z) (fun f => f + dd c z) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    intro i
    simp [hf i, dd_apply c hc]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    intro i
    simp [hf i, dd_apply c hc]
  · intro f _; simp
  · intro f _; simp

lemma card_S (c : Fin n → α) (hc : Function.Injective c) (z : Fin n → Fin 2) :
    (Finset.univ.filter (fun f : α → Fin 2 => ∀ i, f (c i) = z i)).card * 2 ^ n =
      Fintype.card (α → Fin 2) := by
  rw [card_S_eq c hc z]
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (α → Fin 2)))
    (t := (Finset.univ : Finset (Fin n → Fin 2))) (f := fun f i => f (c i))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  rw [h]
  have : ∀ z' : Fin n → Fin 2, ({f ∈ (Finset.univ : Finset (α → Fin 2)) | (fun i => f (c i)) = z'}).card
      = (Finset.univ.filter (fun f : α → Fin 2 => ∀ i, f (c i) = 0)).card := by
    intro z'
    rw [← card_S_eq c hc z']
    congr 1
    ext f
    simp [funext_iff]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul]
  ring

end count


noncomputable def Yf (f : Word 2 m → Fin 2) : Targets 2 m n :=
  fun x => Classical.choose (cons_exists (n := n) f x)

lemma P_iff (f : Word 2 m → Fin 2) (Y : Targets 2 m n) :
    (∀ x, cons f x (Y x)) ↔ Y = Yf f := by
  constructor
  · intro h
    funext x
    exact cons_unique f x _ _ (h x) (Classical.choose_spec (cons_exists (n := n) f x))
  · rintro rfl x
    exact Classical.choose_spec (cons_exists (n := n) f x)

lemma sum_P (f : Word 2 m → Fin 2) (g : Targets 2 m n → ℝ) :
    ∑ Y, (if ∀ x, cons f x (Y x) then g Y else 0) = g (Yf f) := by
  rw [Finset.sum_eq_single (Yf f)]
  · rw [if_pos ((P_iff f _).2 rfl)]
  · intro Y _ hY
    rw [if_neg (fun h => hY ((P_iff f Y).1 h))]
  · simp

noncomputable def cnt (Y : Targets 2 m n) : ℝ :=
  ∑ f : Word 2 m → Fin 2, if ∀ x, cons f x (Y x) then (1 : ℝ) else 0

noncomputable def Kc (m : ℕ) : ℝ := (Fintype.card (Word 2 m → Fin 2) : ℝ)

lemma Kc_pos : 0 < Kc m := by
  unfold Kc; exact_mod_cast Fintype.card_pos

noncomputable def law (hnm : n ≤ m) : TargetLaw 2 m n where
  weight Y := cnt Y / Kc m
  nonneg Y := by
    apply div_nonneg _ Kc_pos.le
    apply Finset.sum_nonneg; intro f _; split_ifs <;> norm_num
  total := by
    rw [← Finset.sum_div, div_eq_one_iff_eq Kc_pos.ne']
    unfold cnt
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun f _ => sum_P f (fun _ => (1 : ℝ)))]
    simp [Kc]
  uniform x y := by
    have h1 : ∀ Y : Targets 2 m n, (if Y x = y then cnt Y / Kc m else 0) =
        (∑ f : Word 2 m → Fin 2,
          if ∀ x, cons f x (Y x) then (if Y x = y then (1 : ℝ) else 0) else 0) / Kc m := by
      intro Y
      unfold cnt
      by_cases h : Y x = y <;> simp [h]
    simp only [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun f _ => sum_P f (fun Y => if Y x = y then (1 : ℝ) else 0))]
    have h2 : ∀ f : Word 2 m → Fin 2, (Yf f x = y) ↔ cons f x y := by
      intro f
      constructor
      · rintro rfl; exact (P_iff f (Yf f)).2 rfl x
      · intro h
        exact cons_unique f x _ _ ((P_iff f (Yf f)).2 rfl x) h
    simp only [h2]
    rw [← Finset.natCast_card_filter]
    have h3 := card_S (cx x y) (cx_inj hnm x y) y
    have h4 : (Finset.univ.filter (fun f : Word 2 m → Fin 2 => cons f x y)) =
        (Finset.univ.filter (fun f : Word 2 m → Fin 2 => ∀ i, f (cx x y i) = y i)) :=
      Finset.filter_congr (fun f _ => Iff.rfl)
    rw [h4]
    have h5 : ((Finset.univ.filter (fun f : Word 2 m → Fin 2 => ∀ i, f (cx x y i) = y i)).card : ℝ)
        * 2 ^ n = Kc m := by
      unfold Kc; exact_mod_cast h3
    rw [div_eq_iff Kc_pos.ne', ← h5]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    field_simp


def Pf (f : Word 2 m → Fin 2) : Kernel 2 m where
  prob c a := if f c = a then 1 else 0
  nonneg c a := by split_ifs <;> norm_num
  row_sum c := by simp

lemma pathProb_le_one (P : Kernel 2 m) (x : Word 2 m) (y : Word 2 n) : pathProb P x y ≤ 1 := by
  unfold pathProb
  apply Finset.prod_le_one (fun i _ => P.nonneg _ _)
  intro i _
  rw [← P.row_sum (context x y i)]
  exact Finset.single_le_sum (fun b _ => P.nonneg _ b) (Finset.mem_univ _)

lemma card_word : (Fintype.card (Word 2 m) : ℝ) = 2 ^ m := by
  simp [Fintype.card_fun]

lemma kernelScore_le_one (P : Kernel 2 m) (Y : Targets 2 m n) : kernelScore P Y ≤ 1 := by
  unfold kernelScore
  rw [div_le_one (by rw [card_word]; positivity)]
  calc ∑ x, pathProb P x (Y x) ≤ ∑ _x : Word 2 m, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => pathProb_le_one P x (Y x))
    _ = _ := by simp

lemma opt_ge (P : Kernel 2 m) (Y : Targets 2 m n) : kernelScore P Y ≤ optimalScore Y :=
  le_ciSup (f := fun P : Kernel 2 m => kernelScore P Y)
    ⟨1, by rintro _ ⟨P, rfl⟩; exact kernelScore_le_one P Y⟩ P

noncomputable def gfrac (m n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun x : Word 2 m => good x n)).card : ℝ) / 2 ^ m

lemma score_Y (f : Word 2 m → Fin 2) (Y : Targets 2 m n) (hY : ∀ x, cons f x (Y x)) :
    gfrac m n ≤ kernelScore (Pf f) Y := by
  unfold gfrac kernelScore
  rw [card_word]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.natCast_card_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with hg
  · apply le_of_eq
    symm
    unfold pathProb
    apply Finset.prod_eq_one
    intro i _
    have := hY x i
    simp only [cx, if_pos hg] at this
    simp [Pf, this]
  · unfold pathProb
    exact Finset.prod_nonneg (fun i _ => (Pf f).nonneg _ _)

lemma score_ge (hnm : n ≤ m) : gfrac m n ≤ expectedScore (law hnm) := by
  unfold expectedScore
  have htot := (law hnm).total
  calc gfrac m n = ∑ Y, (law hnm).weight Y * gfrac m n := by
        rw [← Finset.sum_mul, htot, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro Y _
      by_cases h0 : (law hnm).weight Y = 0
      · rw [h0]; simp
      · apply mul_le_mul_of_nonneg_left _ ((law hnm).nonneg Y)
        have hc : cnt Y ≠ 0 := by
          intro hc; apply h0; show cnt Y / Kc m = 0; rw [hc, zero_div]
        obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        have hP : ∀ x, cons f x (Y x) := by
          by_contra hP; exact hf (if_neg hP)
        exact (score_Y f Y hP).trans (opt_ge _ Y)


lemma gfrac_ge (hm : 2 * n ≤ m) : 1 - (n * 4 ^ n : ℝ) / 2 ^ m ≤ gfrac m n := by
  unfold gfrac
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Word 2 m))) (fun x : Word 2 m => good x n)
  have h2 := card_bad (m := m) (n := n) hm
  have h3 : ((Finset.univ : Finset (Word 2 m)).card : ℝ) = 2 ^ m := by
    rw [Finset.card_univ]; exact card_word
  have h1' : ((Finset.univ.filter (fun x : Word 2 m => good x n)).card : ℝ) +
      ((Finset.univ.filter (fun x : Word 2 m => ¬ good x n)).card : ℝ) = 2 ^ m := by
    rw [← h3]; exact_mod_cast h1
  have h2' : ((Finset.univ.filter (fun x : Word 2 m => ¬ good x n)).card : ℝ) ≤ n * 4 ^ n := by
    exact_mod_cast h2
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos, one_mul]
  linarith

end OMA.W207c

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507023.main) := by
  intro h
  obtain ⟨b, C, ρ, _, hb1, hC, hρ0, hρ1, hmain⟩ := h 2 le_rfl
  set δ := (1 - b) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ0 (by linarith : (0 : ℝ) < C + 1)) hρ1
  have hCρ : C * ρ ^ n < δ := by
    have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).1 hn
    nlinarith
  obtain ⟨M, hM⟩ := hmain n δ hδ0
  obtain ⟨K, hK⟩ := exists_nat_gt ((n * 4 ^ n : ℝ) / δ)
  set m := M + 2 * n + K with hm
  have hle := hM m (by omega) (OMA.W207c.law (n := n) (m := m) (by omega))
  have hge := OMA.W207c.score_ge (n := n) (m := m) (by omega)
  have hg := OMA.W207c.gfrac_ge (n := n) (m := m) (by omega)
  have hKm : (K : ℝ) < 2 ^ m := by
    have : K < 2 ^ m := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    exact_mod_cast this
  have hsmall : (n * 4 ^ n : ℝ) / 2 ^ m < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ0).1 (hK.trans hKm)
    linarith
  linarith

