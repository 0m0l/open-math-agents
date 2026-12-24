import OMAStatements.S_mo_447673_roots
import Mathlib

open OMA.S_mo_447673_roots Finset Set

private noncomputable def F {n : ℕ} (x c : Fin n → ℝ) (p t : ℝ) :=
  ∑ i, c i * (x i - t) ^ p

private theorem smoothF {n : ℕ} (x c : Fin n → ℝ) (p t : ℝ)
    (h : ∀ i, t < x i ∨ 0 < p) : ContinuousAt (F x c p) t := by
  unfold F
  refine tendsto_finsetSum _ fun i _ => ?_
  exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
    ((h i).imp (fun a => (sub_pos.mpr a).ne') (fun a => a.le)))

private theorem diffF {n : ℕ} (x c : Fin n → ℝ) (p t : ℝ)
    (h : ∀ i, t < x i) :
    HasDerivAt (F x c p) (F x (fun i => -p * c i) (p-1) t) t := by
  unfold F
  apply HasDerivAt.fun_sum
  intro i _
  convert! (((hasDerivAt_id' t).const_sub (x i)).rpow_const
    (p := p) (Or.inl (sub_pos.mpr (h i)).ne')).const_mul (c i) using 1
  ring

-- Normalization kills the final column under differentiation.
private theorem dropLast {n : ℕ} (x c : Fin (n+1) → ℝ) (p t : ℝ)
    (h : ∀ i, t < x i) :
    let X := x (Fin.last n)
    HasDerivAt (fun s => F x c p s * (X-s)^(-p))
      (F (fun i : Fin n => x i.castSucc)
        (fun i => c i.castSucc * p * (x i.castSucc-X)) (p-1) t * (X-t)^(-p-1)) t := by
  intro X
  have hx : X - t ≠ 0 := (sub_pos.mpr (h _)).ne'
  convert! (diffF x c p t h).mul (((hasDerivAt_id' t).const_sub X).rpow_const
    (p := -p) (Or.inl hx)) using 1
  unfold F
  rw [Fin.sum_univ_castSucc (f := fun i => -p * c i * (x i - t) ^ (p - 1)),
      Fin.sum_univ_castSucc (f := fun i => c i * (x i - t) ^ p)]
  change _ = (_ + -p * c (Fin.last n) * (X - t) ^ (p - 1)) * _ +
    (_ + c (Fin.last n) * (X - t) ^ p) * _
  rw [add_mul, add_mul, add_add_add_comm, show
      -p * c (Fin.last n) * (X-t)^(p-1) * (X-t)^(-p) +
      c (Fin.last n) * (X-t)^p * (-1 * -p * (X-t)^(-p-1)) = 0 by
        rw [Real.rpow_sub_one hx, Real.rpow_sub_one hx]; field_simp; ring, add_zero]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : x i.castSucc - t ≠ 0 := (sub_pos.mpr (h _)).ne'
  simp only [Real.rpow_sub_one hx, Real.rpow_sub_one hi]
  field_simp
  ring

private theorem independent {n : ℕ} (x y c : Fin n → ℝ) (p : ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hp : ∀ m : ℕ, p ≠ m)
    (hs : ∀ i j, y i < x j ∨ (y i = x j ∧ 0 < p ∧ 1 < n))
    (hz : ∀ i, F x c p (y i) = 0) : c = 0 := by
  induction n generalizing p with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let X := x (Fin.last n)
    have hX (i) : y i < X := by
      rcases hs i (Fin.last n) with h | ⟨e,_,hn⟩
      · exact h
      have hg := hx (show (0 : Fin (n+1)) < Fin.last n by change 0 < n; omega)
      rcases hs i 0 with hh | hh
      · exact (hh.trans hg)
      · exact hh.1.trans_lt hg
    let d := fun i : Fin n => c i.castSucc * p * (x i.castSucc - X)
    let x' := fun i : Fin n => x i.castSucc
    have hr (i : Fin n) : ∃ z ∈ Ioo (y i.castSucc) (y i.succ), F x' d (p-1) z = 0 := by
      let G := fun t => F x c p t * (X-t)^(-p)
      have hc : ContinuousOn G (Icc (y i.castSucc) (y i.succ)) := by
        intro t ht
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.mul (smoothF _ _ _ _ ?_)
        · exact (continuousAt_const.sub continuousAt_id).rpow_const
            (Or.inl (sub_pos.mpr (ht.2.trans_lt (hX _))).ne')
        · intro j
          exact (hs i.succ j).imp (ht.2.trans_lt ·) (fun h => h.2.1)
      have hder (t) (ht : t ∈ Ioo (y i.castSucc) (y i.succ)) :
          HasDerivAt G (F x' d (p-1) t * (X-t)^(-p-1)) t := by
        apply dropLast
        intro j
        exact ht.2.trans_le ((hs i.succ j).elim le_of_lt (fun h => h.1.le))
      obtain ⟨z,hz',he⟩ := exists_hasDerivAt_eq_zero (hy Fin.castSucc_lt_succ)
        hc (by simp [G,hz]) hder
      exact ⟨z,hz', (mul_eq_zero.mp he).resolve_right
        (Real.rpow_pos_of_pos (sub_pos.mpr (hz'.2.trans (hX _))) _).ne'⟩
    choose z hzi hzero using hr
    have hzm : StrictMono z := by
      intro i j hij
      exact (hzi i).2.trans_le (le_trans (hy.monotone (show i.succ ≤ j.castSucc from hij))
        (hzi j).1.le)
    have hd : d = 0 := by
      apply ih x' z d (p-1) (fun _ _ h => hx (Fin.castSucc_lt_castSucc_iff.mpr h)) hzm _ _ hzero
      · intro m he
        apply hp (m+1)
        push_cast
        linarith
      · intro i j
        exact Or.inl ((hzi i).2.trans_le ((hs i.succ j.castSucc).elim le_of_lt (fun h => h.1.le)))
    have hcs (i : Fin n) : c i.castSucc = 0 := by
      have ht := congrFun hd i
      change c i.castSucc * p * (x i.castSucc - X) = 0 at ht
      have hne : x i.castSucc ≠ X := (hx (Fin.castSucc_lt_last i)).ne
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hne))).resolve_right
        (by simpa using hp 0)
    funext i
    refine Fin.lastCases ?_ (fun j => hcs j) i
    have ht := hz 0
    unfold F at ht
    rw [Fin.sum_univ_castSucc] at ht
    simp only [hcs, zero_mul, Finset.sum_const_zero, zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_right (Real.rpow_pos_of_pos (sub_pos.mpr (hX 0)) p).ne'

private noncomputable def evMap {ι κ : Type} [Fintype ι] (m : ι → κ → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun c j := ∑ i, c i * m i j
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]

-- The transpose has trivial kernel, so its image contains every coordinate vector.
private theorem transpose {n : ℕ} (m : Fin n → Fin n → ℝ)
    (hm : ∀ c : Fin n → ℝ, (∀ j, ∑ i, c i * m i j = 0) → c = 0)
    (k : Fin n → ℝ) (hk : ∀ i, ∑ j, k j * m i j = 0) : k = 0 := by
  have hi : Function.Injective (evMap m) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun c hc => hm c (fun j => congrFun hc j)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := evMap m) rfl).mp hi
  funext j
  obtain ⟨c,hc⟩ := hs (fun l => if j = l then 1 else 0)
  calc
    k j = ∑ l, k l * (evMap m c) l := by rw [hc]; simp
    _ = ∑ i, c i * ∑ l, k l * m i l := by
      simp only [evMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intros
      ring
    _ = 0 := by simp [hk]

private theorem sharp {n : ℕ} (hn : 2 ≤ n) (m : ℝ → Fin n → ℝ)
    (Z : Finset ℝ) (hc : Z.card = n-1) :
    ∃ k : Fin n → ℝ, k ≠ 0 ∧ ∀ t ∈ Z, ∑ i, k i * m t i = 0 := by
  let E := evMap (fun i (t : ↥Z) => m t i)
  have h : LinearMap.ker E ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc, Fintype.card_fin]
    omega
  obtain ⟨k, hk, hne⟩ := (LinearMap.ker E).ne_bot_iff.mp h
  exact ⟨k, hne, fun t ht => congrFun (LinearMap.mem_ker.mp hk) ⟨t,ht⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_447673_roots.main := by
  intro n hn a b hab sep
  have ha : StrictMono a := fun i j hij => (hab i).trans (sep i j hij)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk Z hz
    by_contra! h
    obtain ⟨s,hsub,hc⟩ := Finset.exists_subset_card_eq (s := Z) (n := n) (by omega)
    let x := s.orderEmbOfFin hc
    have hh (i) := hz _ (hsub (s.orderEmbOfFin_mem hc i))
    apply hk
    refine transpose (fun i j => Real.sqrt (x i - a j)) ?_ k (fun i => (hh i).2)
    intro c he
    apply independent x a c (1/2) x.strictMono ha
    · intro m
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · norm_num
      · have : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith
    · intro i j
      exact ((hh j).1 i).lt_or_eq.imp id (fun heq => ⟨heq, by norm_num, hn⟩)
    · intro i
      simpa only [F, Real.sqrt_eq_rpow] using he i
  · intro k hk Z hz
    by_contra! h
    obtain ⟨s,hsub,hc⟩ := Finset.exists_subset_card_eq (s := Z) (n := n) (by omega)
    let x := s.orderEmbOfFin hc
    have hh (i) := hz _ (hsub (s.orderEmbOfFin_mem hc i))
    apply hk
    refine transpose (fun i j => Real.sqrt (x i - a j) - Real.sqrt (x i - b j)) ?_ k
      (fun i => (hh i).2)
    intro c he
    have hr (i) : ∃ t ∈ Ioo (a i) (b i), F x (fun j => -(1/2) * c j) (1/2-1) t = 0 := by
      apply exists_hasDerivAt_eq_zero (f := F x c (1/2)) (hab i)
      · exact fun t _ => (smoothF x c _ t (fun _ => Or.inr (by norm_num))).continuousWithinAt
      · apply sub_eq_zero.mp
        simpa only [F, Real.sqrt_eq_rpow, mul_sub, Finset.sum_sub_distrib] using he i
      · exact fun t ht => diffF x c _ t (fun j => ht.2.trans_le ((hh j).1 i))
    choose y hy hyz using hr
    have hmono : StrictMono y := fun i j hij => (hy i).2.trans ((sep i j hij).trans (hy j).1)
    have heq := independent x y _ _ x.strictMono hmono
      (by intro m; have h0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg m; linarith)
      (fun i j => Or.inl ((hy i).2.trans_le ((hh j).1 i))) hyz
    funext i
    exact (mul_eq_zero.mp (congrFun heq i)).resolve_left (by norm_num)
  · intro Z hc _
    exact sharp hn (fun x i => Real.sqrt (x-a i)) Z hc
  · intro Z hc _
    exact sharp hn (fun x i => Real.sqrt (x-a i) - Real.sqrt (x-b i)) Z hc

