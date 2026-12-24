import OMAStatements.S_mo_166303_general

-- Problem: Asymptotic covariance and concentration of power occurrences in random binary words
-- Upstream: statements/mo-166303-general.lean (declaration OMA.S_mo_166303_general.main)
-- Credit: @heitorefernandes

/-! "$u^k$ occurs at position $i$ with $|u| = l$" is a linear condition on $w \in \mathbb{F}_2^n$: it cuts
out the subspace `E k n (i, l)`. For subspaces $P(A \cap B)\,P(A + B) = P(A)\,P(B)$, so every pair of
occurrences contributes $P(A \cap B)(1 - P(A + B)) \ge 0$ to the covariance.
Upper bound: the contribution vanishes when the two factors are disjoint, since then $A + B$ is
everything, and is at most $2^{-\max(l, l')}$ otherwise; at most $jl + kl'$ positions $i'$ overlap, and
the sum over $l, l'$ converges. Lower bound: the pairs $(i, 1), (i, 1)$ give at least $2^{-(j+k+1)}$
each. The means are at least $(n - k)2^{-k}$, which gives the second part. -/

namespace Mo166303
open Filter Asymptotics OMA.S_mo_166303_general
open scoped BigOperators

abbrev V (n : ℕ) := Fin n → ZMod 2

def E (k n : ℕ) (p : ℕ × ℕ) : Submodule (ZMod 2) (V n) where
  carrier := {w | ∀ a b : Fin n, p.1 ≤ a → (b : ℕ) = a + p.2 → (b : ℕ) < p.1 + k * p.2 → w a = w b}
  add_mem' h h' a b x y z := by simp [h a b x y z, h' a b x y z]
  zero_mem' := by simp
  smul_mem' c w h a b x y z := by simp [h a b x y z]

noncomputable def P {n : ℕ} (A : Submodule (ZMod 2) (V n)) : ℝ := (Nat.card A : ℝ) / 2 ^ n

def S (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.Icc 1 n).filter fun p => p.1 + k * p.2 ≤ n

lemma P_eq {n : ℕ} (A : Submodule (ZMod 2) (V n)) :
    P A = 2 ^ (Module.finrank (ZMod 2) A) / 2 ^ n := by
  rw [P, Module.natCard_eq_pow_finrank (K := ZMod 2)]
  simp

lemma P_mul {n : ℕ} (A B : Submodule (ZMod 2) (V n)) : P (A ⊓ B) * P (A ⊔ B) = P A * P B := by
  simp only [P_eq, div_mul_div_comm, ← pow_add, ← Submodule.finrank_sup_add_finrank_inf_eq A B, add_comm]

lemma P_top {n : ℕ} : P (⊤ : Submodule (ZMod 2) (V n)) = 1 := by
  simp [P_eq]

lemma P_mono {n : ℕ} {A B : Submodule (ZMod 2) (V n)} (h : A ≤ B) : P A ≤ P B := by
  rw [P_eq, P_eq]
  gcongr
  · norm_num
  · exact Submodule.finrank_mono h

lemma P_nonneg {n : ℕ} (A : Submodule (ZMod 2) (V n)) : 0 ≤ P A := by unfold P; positivity

lemma card_box (n i m : ℕ) (h : i + m ≤ n) :
    ((Fintype.piFinset fun a : Fin n => if i ≤ (a : ℕ) ∧ (a : ℕ) < i + m then ({0} : Finset (ZMod 2))
      else Finset.univ).card : ℝ) / 2 ^ n = (1 / 2) ^ m := by
  have h1 : (Finset.univ.filter fun a : Fin n => i ≤ (a : ℕ) ∧ (a : ℕ) < i + m).card = m := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun a => if i ≤ a ∧ a < i + m then 1 else 0) n,
      ← Finset.card_filter]
    rw [show (Finset.range n).filter (fun a => i ≤ a ∧ a < i + m) = Finset.Ico i (i + m) by
      ext; simp; omega]
    simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun a : Fin n => i ≤ (a : ℕ) ∧ (a : ℕ) < i + m)
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, ZMod.card,
    Finset.prod_ite, Finset.prod_const, one_pow, one_mul]
  rw [show (2 : ℝ) ^ n = 2 ^ m * 2 ^ _ by rw [← pow_add, h2]]
  push_cast
  field_simp
  simp

lemma P_ge {n : ℕ} (A : Submodule (ZMod 2) (V n)) (i m : ℕ) (h : i + m ≤ n)
    (H : ∀ w : V n, (∀ a : Fin n, i ≤ (a : ℕ) → (a : ℕ) < i + m → w a = 0) → w ∈ A) :
    (1 / 2) ^ m ≤ P A := by
  rw [← card_box n i m h, P]
  gcongr
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun w => ⟨w.1, H _ fun a h1 h2 => ?_⟩) fun x y h => ?_
  · have := Fintype.mem_piFinset.1 w.2 a
    rw [if_pos ⟨h1, h2⟩] at this
    exact Finset.mem_singleton.1 this
  · exact Subtype.ext (congrArg (fun z => z.1) h)

lemma P_le {k n : ℕ} (hk : 2 ≤ k) (p : ℕ × ℕ) (h : p.1 + k * p.2 ≤ n) :
    P (E k n p) ≤ (1 / 2) ^ p.2 := by
  have h0 : 2 * p.2 ≤ k * p.2 := Nat.mul_le_mul_right _ hk
  rw [← card_box n (p.1 + p.2) p.2 (by omega), P]
  gcongr
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun w => ⟨fun a =>
    if p.1 + p.2 ≤ (a : ℕ) ∧ (a : ℕ) < p.1 + p.2 + p.2 then 0 else w.1 a, ?_⟩) fun x y h => ?_
  · rw [Fintype.mem_piFinset]
    intro a
    split_ifs <;> simp
  · have h3 : ∀ a : Fin n, ¬(p.1 + p.2 ≤ (a : ℕ) ∧ (a : ℕ) < p.1 + p.2 + p.2) → x.1 a = y.1 a := by
      intro a ha
      simpa [ha] using congrFun (Subtype.ext_iff.1 h) a
    ext a
    by_cases ha : p.1 + p.2 ≤ (a : ℕ) ∧ (a : ℕ) < p.1 + p.2 + p.2
    · have hx := x.2 ⟨a - p.2, by omega⟩ a (by simp; omega) (by simp; omega) (by omega)
      have hy := y.2 ⟨a - p.2, by omega⟩ a (by simp; omega) (by simp; omega) (by omega)
      rw [← hx, ← hy, h3 _ (by simp; omega)]
    · rw [h3 a ha]

lemma E_anti {j k n : ℕ} (h : j ≤ k) (p : ℕ × ℕ) : E k n p ≤ E j n p := fun w hw a b x y z =>
  hw a b x y (z.trans_le (by gcongr))

lemma sup_top {j k n : ℕ} (p q : ℕ × ℕ) (h : p.1 + j * p.2 ≤ q.1 ∨ q.1 + k * q.2 ≤ p.1) :
    E j n p ⊔ E k n q = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [Submodule.mem_sup]
  refine ⟨fun a => if p.1 ≤ (a : ℕ) ∧ (a : ℕ) < p.1 + j * p.2 then 0 else w a, ?_,
    fun a => if p.1 ≤ (a : ℕ) ∧ (a : ℕ) < p.1 + j * p.2 then w a else 0, ?_, ?_⟩
  · intro a b x y z
    simp only
    rw [if_pos (by omega), if_pos (by omega)]
  · intro a b x y z
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
  · ext a
    simp only [Pi.add_apply]
    split_ifs <;> simp

lemma flat_get (u : List (Fin 2)) (k m : ℕ) (h : m < k * u.length) :
    (List.replicate k u).flatten[m]? = u[m % u.length]? := by
  induction k generalizing m with
  | zero => simp at h
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hm : m < u.length
    · rw [List.getElem?_append_left hm, Nat.mod_eq_of_lt hm]
    · rw [List.getElem?_append_right (by omega), ih _ (by rw [Nat.succ_mul] at h; omega),
        ← Nat.mod_eq_sub_mod (by omega)]

lemma bridge {k n : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin 2) (p : ℕ × ℕ) (hp : 1 ≤ p.2) :
    (∃ u : List (Fin 2), u.length = p.2 ∧ (List.replicate k u).flatten <+: (List.ofFn w).drop p.1) ↔
      p.1 + k * p.2 ≤ n ∧ w ∈ E k n p := by
  obtain ⟨i, l⟩ := p
  simp only at hp ⊢
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hp
  have get : ∀ a : Fin n, (List.ofFn w)[(a : ℕ)]? = some (w a) := fun a => by simp
  constructor
  · rintro ⟨u, rfl, h⟩
    have hl := h.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_drop, List.length_ofFn] at hl
    refine ⟨by omega, fun a b x y z => ?_⟩
    simp only at x y z
    have key : ∀ c : Fin n, i ≤ c → (c : ℕ) < i + k * u.length →
        some (w c) = u[(c - i) % u.length]? := by
      intro c h1 h2
      have h3 : (c : ℕ) - i < (List.replicate k u).flatten.length := by simp; omega
      rw [← get c, ← flat_get u k _ (by omega), List.getElem?_eq_getElem h3,
        ← List.prefix_iff_getElem?.1 h _ h3, List.getElem?_drop, Nat.add_sub_cancel' h1]
    apply Option.some_injective
    refine (key a x (by omega)).trans (Eq.trans ?_ (key b (by omega) z).symm)
    rw [y, show (a : ℕ) + u.length - i = a - i + u.length by omega, Nat.add_mod_right]
  · rintro ⟨h, hw⟩
    have h1 : l ≤ k * l := Nat.le_mul_of_pos_left _ hk
    have hu : (((List.ofFn w).drop i).take l).length = l := by simp; omega
    refine ⟨((List.ofFn w).drop i).take l, hu, ?_⟩
    have per : ∀ m (hm : m < k * l), w ⟨i + m, by omega⟩ =
        w ⟨i + m % l, by have := Nat.mod_le m l; omega⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        by_cases hml : m < l
        · simp only [Nat.mod_eq_of_lt hml]
        · rw [← hw ⟨i + (m - l), by omega⟩ ⟨i + m, by omega⟩ (by simp) (by simp; omega) (by simp; omega),
            ih (m - l) (by omega) (by omega)]
          simp only [← Nat.mod_eq_sub_mod (not_lt.1 hml)]
    rw [List.prefix_iff_getElem?]
    intro m hm
    have hm' : m < k * l := by
      simpa [hu] using hm
    have hml := Nat.mod_lt m hp
    rw [← List.getElem?_eq_getElem hm, flat_get _ k m (by rwa [hu]), hu, List.getElem?_take_of_lt hml,
      List.getElem?_drop, List.getElem?_drop, get ⟨i + m, by omega⟩, get ⟨i + m % l, by omega⟩, per m hm']

open Classical in
lemma occ_eq {k n : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin 2) :
    (occ k w : ℝ) = ∑ p ∈ S k n, if w ∈ E k n p then (1 : ℝ) else 0 := by
  rw [← Finset.natCast_card_filter, occ, S, Finset.filter_filter]
  congr 2
  refine Finset.filter_congr fun p hp => bridge hk w p ?_
  simp at hp
  omega

open Classical in
lemma exp_ind {n : ℕ} (A : Submodule (ZMod 2) (V n)) :
    (𝔼 w : Fin n → Fin 2, if w ∈ A then (1 : ℝ) else 0) = P A := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.natCast_card_filter, P, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp
  rfl

lemma mean_eq {k n : ℕ} (hk : 1 ≤ k) : mean k n = ∑ p ∈ S k n, P (E k n p) := by
  classical
  simp only [mean, occ_eq hk, Finset.expect_sum_comm, exp_ind]

lemma cov_eq {j k n : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) : cov j k n =
    ∑ p ∈ S j n, ∑ q ∈ S k n, (P (E j n p ⊓ E k n q) - P (E j n p) * P (E k n q)) := by
  classical
  have h : ∀ (A B : Submodule (ZMod 2) (V n)) (w : Fin n → Fin 2),
      ((if w ∈ A then (1 : ℝ) else 0) * if w ∈ B then (1 : ℝ) else 0) = if w ∈ A ⊓ B then 1 else 0 := by
    intro A B w
    have h0 : w ∈ A ⊓ B ↔ w ∈ A ∧ w ∈ B := Submodule.mem_inf (M := V n) (x := w)
    by_cases h1 : w ∈ A <;> by_cases h2 : w ∈ B <;> simp [h0, h1, h2]
  simp only [cov, mean_eq hj, mean_eq hk, occ_eq hj, occ_eq hk, Finset.sum_mul_sum, h,
    Finset.expect_sum_comm, exp_ind, Finset.sum_sub_distrib]

lemma term_eq {n : ℕ} (A B : Submodule (ZMod 2) (V n)) :
    P (A ⊓ B) - P A * P B = P (A ⊓ B) * (1 - P (A ⊔ B)) := by
  rw [← P_mul]; ring

lemma P_le_one {n : ℕ} (A : Submodule (ZMod 2) (V n)) : P A ≤ 1 := P_top (n := n) ▸ P_mono le_top

lemma term_nonneg {n : ℕ} (A B : Submodule (ZMod 2) (V n)) : 0 ≤ P (A ⊓ B) - P A * P B := by
  rw [term_eq]
  exact mul_nonneg (P_nonneg _) (sub_nonneg.2 (P_le_one _))

lemma mem_S {k n i : ℕ} (hk : 1 ≤ k) (h : i + k ≤ n) : (i, 1) ∈ S k n := by
  simp [S]; omega

lemma E_ge (k n i m : ℕ) (h : i + m ≤ n) (hm : k ≤ m) (w : V n)
    (hw : ∀ a : Fin n, i ≤ (a : ℕ) → (a : ℕ) < i + m → w a = 0) : w ∈ E k n (i, 1) := by
  intro a b x y z
  simp only at x y z
  rw [hw a x (by omega), hw b (by omega) (by omega)]

lemma sum_diag {k n m : ℕ} (hk : 1 ≤ k) (h : m + k ≤ n + 1) (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ i ∈ Finset.range m, f (i, 1) ≤ ∑ p ∈ S k n, f p := by
  rw [← Finset.sum_image (f := f) (g := fun i => (i, 1)) (by intro a _ b _ h; simpa using h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hf p
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
  exact mem_S hk (by simp at hi; omega)

lemma cov_lower {j k n : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hn : j + k ≤ n) :
    ((n : ℝ) - (j + k)) * (1 / 2) ^ (j + k + 1) ≤ cov j k n := by
  rw [cov_eq (by omega) (by omega)]
  calc ((n : ℝ) - (j + k)) * (1 / 2) ^ (j + k + 1)
      = ∑ i ∈ Finset.range (n - (j + k)), (1 / 2 : ℝ) ^ (j + k + 1) := by
        simp [Nat.cast_sub hn]
    _ ≤ ∑ i ∈ Finset.range (n - (j + k)),
        (P (E j n (i, 1) ⊓ E k n (i, 1)) - P (E j n (i, 1)) * P (E k n (i, 1))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        rw [term_eq]
        have h1 : (1 / 2 : ℝ) ^ (j + k) ≤ P (E j n (i, 1) ⊓ E k n (i, 1)) :=
          P_ge _ i (j + k) (by omega) fun w hw => Submodule.mem_inf.2
            ⟨E_ge j n i _ (by omega) (by omega) w hw, E_ge k n i _ (by omega) (by omega) w hw⟩
        have h2 : P (E j n (i, 1) ⊔ E k n (i, 1)) ≤ 1 / 2 :=
          (P_mono (sup_le (E_anti hj _) (E_anti hk _))).trans
            ((P_le le_rfl (i, 1) (by simp; omega)).trans (by norm_num))
        rw [pow_succ]
        have : (0 : ℝ) < (1 / 2) ^ (j + k) := by positivity
        nlinarith
    _ ≤ ∑ i ∈ Finset.range (n - (j + k)), ∑ q ∈ S k n,
        (P (E j n (i, 1) ⊓ E k n q) - P (E j n (i, 1)) * P (E k n q)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        exact Finset.single_le_sum (f := fun q =>
          P (E j n (i, 1) ⊓ E k n q) - P (E j n (i, 1)) * P (E k n q))
          (fun q _ => term_nonneg _ _) (mem_S (by omega) (by omega))
    _ ≤ _ := sum_diag (by omega) (by omega) (fun p => ∑ q ∈ S k n,
        (P (E j n p ⊓ E k n q) - P (E j n p) * P (E k n q)))
        fun p => Finset.sum_nonneg fun q _ => term_nonneg _ _

lemma mean_lower {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) - k) * (1 / 2) ^ k ≤ mean k n := by
  rw [mean_eq hk]
  calc ((n : ℝ) - k) * (1 / 2) ^ k = ∑ i ∈ Finset.range (n - k), (1 / 2 : ℝ) ^ k := by
        simp [Nat.cast_sub hn]
    _ ≤ ∑ i ∈ Finset.range (n - k), P (E k n (i, 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        exact P_ge _ i k (by omega) (E_ge k n i k (by omega) le_rfl)
    _ ≤ _ := sum_diag hk (by omega) (fun p => P (E k n p)) fun p => P_nonneg _

lemma num_bound (j k l l' : ℕ) : ((j * l + k * l' : ℕ) : ℝ) * (1 / 2) ^ (max l l') ≤
    (j + k) * 8 * ((3 / 4) ^ l * (3 / 4) ^ l') := by
  set M := max l l'
  have h1 : (l : ℝ) ≤ M := by exact_mod_cast le_max_left _ _
  have h2 : (l' : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
  have h3 : (M : ℝ) ≤ 8 * (9 / 8) ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 8 by norm_num) M
    norm_num at this
    linarith
  have h4 : (M : ℝ) * (1 / 2) ^ M ≤ 8 * ((3 / 4) ^ l * (3 / 4) ^ l') := by
    calc (M : ℝ) * (1 / 2) ^ M ≤ 8 * (9 / 8) ^ M * (1 / 2) ^ M := by gcongr
      _ = 8 * ((3 / 4) ^ M * (3 / 4) ^ M) := by
        rw [mul_assoc, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ _ := by
        have a := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num) (le_max_left l l')
        have b := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num) (le_max_right l l')
        gcongr
  calc ((j * l + k * l' : ℕ) : ℝ) * (1 / 2) ^ M ≤ ((j + k) * M) * (1 / 2) ^ M := by
        push_cast
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    _ = (j + k) * (M * (1 / 2) ^ M) := by ring
    _ ≤ (j + k) * (8 * ((3 / 4) ^ l * (3 / 4) ^ l')) := by gcongr
    _ = _ := by ring

lemma geo (n : ℕ) : ∑ l ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ l ≤ 4 := by
  have h := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
  refine (h.sum_le_tsum _ fun _ _ => by positivity).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma count (n i a b : ℕ) :
    ((Finset.range n).filter fun i' => i < i' + b ∧ i' < i + a).card ≤ a + b := by
  refine (Finset.card_le_card (t := Finset.Ico (i + 1 - b) (i + a)) fun x hx => ?_).trans ?_
  · simp at hx ⊢; omega
  · simp; omega

lemma cov_upper {j k n : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) : cov j k n ≤ (j + k) * 128 * n := by
  rw [cov_eq (by omega) (by omega)]
  set g : ℕ × ℕ → ℕ × ℕ → ℝ := fun p q =>
    if p.1 < q.1 + k * q.2 ∧ q.1 < p.1 + j * p.2 then (1 / 2) ^ (max p.2 q.2) else 0 with hg
  have g0 : ∀ p q, 0 ≤ g p q := fun p q => by simp only [hg]; split_ifs <;> positivity
  have term : ∀ p ∈ S j n, ∀ q ∈ S k n,
      P (E j n p ⊓ E k n q) - P (E j n p) * P (E k n q) ≤ g p q := by
    intro p hp q hq
    have hp := (Finset.mem_filter.1 hp).2
    have hq := (Finset.mem_filter.1 hq).2
    simp only [hg]
    split_ifs with h
    · have h1 := P_mono (inf_le_left (a := E j n p) (b := E k n q)) |>.trans (P_le hj p hp)
      have h2 := P_mono (inf_le_right (a := E j n p) (b := E k n q)) |>.trans (P_le hk q hq)
      have h3 := mul_nonneg (P_nonneg (E j n p)) (P_nonneg (E k n q))
      rcases max_choice p.2 q.2 with h | h <;> rw [h] <;> linarith
    · rw [term_eq, sup_top p q (by omega), P_top]; simp
  calc _ ≤ ∑ p ∈ S j n, ∑ q ∈ S k n, g p q :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => term p hp q hq
    _ ≤ ∑ p ∈ S j n, ∑ q ∈ Finset.range n ×ˢ Finset.Icc 1 n, g p q :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun q _ _ => g0 p q
    _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.Icc 1 n, ∑ q ∈ Finset.range n ×ˢ Finset.Icc 1 n, g p q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun p _ _ => Finset.sum_nonneg fun q _ => g0 p q
    _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.Icc 1 n, (j + k) * 32 * (3 / 4 : ℝ) ^ p.2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_product_right]
        calc _ ≤ ∑ l' ∈ Finset.Icc 1 n, (j + k) * 8 * ((3 / 4 : ℝ) ^ p.2 * (3 / 4) ^ l') := by
              refine Finset.sum_le_sum fun l' _ => ?_
              simp only [hg]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              refine le_trans ?_ (num_bound j k p.2 l')
              gcongr
              exact count n p.1 (j * p.2) (k * l')
          _ = (j + k) * 8 * (3 / 4 : ℝ) ^ p.2 * ∑ l' ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ l' := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (j + k) * 8 * (3 / 4 : ℝ) ^ p.2 * 4 := by gcongr; exact geo n
          _ = _ := by ring
    _ = n * ((j + k) * 32 * ∑ l ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ l) := by
        rw [Finset.sum_product]; simp [Finset.mul_sum]
    _ ≤ n * ((j + k) * 32 * 4) := by gcongr; exact geo n
    _ = _ := by ring

end Mo166303

open Filter Asymptotics OMA.S_mo_166303_general Mo166303 in
theorem OMA.solution : type_of% @OMA.S_mo_166303_general.main := by
  intro j k hj hk
  have nn : ∀ n, 0 ≤ cov j k n := fun n => by
    rw [cov_eq (by omega) (by omega)]
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => term_nonneg _ _
  have up : (fun n => cov j k n) =O[atTop] (fun n => (n : ℝ)) :=
    IsBigO.of_bound ((j + k) * 128) (Eventually.of_forall fun n => by
      simpa [abs_of_nonneg (nn n)] using cov_upper hj hk)
  have mn : ∀ k, 2 ≤ k → (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n => mean k n) := fun k hk => by
    refine IsBigO.of_bound (2 * 2 ^ k) ((eventually_ge_atTop (2 * k)).mono fun n hn => ?_)
    have h := mean_lower (k := k) (n := n) (by omega) (by omega)
    have h2 : (2 * k : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
    rw [Real.norm_natCast, Real.norm_eq_abs]
    nlinarith [le_abs_self (mean k n), show (0 : ℝ) < 2 ^ k by positivity]
  refine ⟨⟨up, ?_⟩, ?_⟩
  · refine IsBigO.of_bound (2 * 2 ^ (j + k + 1)) ((eventually_ge_atTop (2 * (j + k))).mono fun n hn => ?_)
    have h := cov_lower (n := n) hj hk (by omega)
    have h2 : (2 * (j + k) : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
    rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (nn n)]
    linarith
  · refine up.trans_isLittleO (IsLittleO.trans_isBigO ?_ ((mn j hj).mul (mn k hk)))
    have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
      (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop
    simpa using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO h1
