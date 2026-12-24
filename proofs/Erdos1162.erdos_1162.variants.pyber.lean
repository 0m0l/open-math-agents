import FormalConjectures.ErdosProblems.«1162»

section
open Finset Filter Real

private lemma gen {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (H : Subgroup G) (a : ℕ)
    (hH : Nat.card H = p ^ a) (L : ℕ) : ∀ K : Subgroup G, K ≤ H → Nat.card H < p ^ L * Nat.card K →
    ∃ v : Fin L → G, (∀ i, v i ∈ H) ∧ K ⊔ Subgroup.closure (Set.range v) = H := by
  induction L with
  | zero => intro K hK h; simp at h; exact absurd (Subgroup.card_le_of_le hK) (by omega)
  | succ L ih =>
    intro K hK h; by_cases e : K = H
    · exact ⟨fun _ => 1, fun _ => H.one_mem, by simp [e]⟩
    obtain ⟨x, hx, hxK⟩ := SetLike.exists_of_lt (hK.lt_of_ne e)
    have hle := sup_le hK (Subgroup.zpowers_le.2 hx)
    obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le (le_sup_left : K ≤ K ⊔ Subgroup.zpowers x)
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (hH ▸ (Dvd.intro_left _ hm.symm).trans (Subgroup.card_dvd_of_le hle))
    have hlt : Nat.card H < p ^ L * Nat.card ↥(K ⊔ Subgroup.zpowers x) := by
      rcases i with _ | i
      · exact absurd (Subgroup.eq_of_le_of_card_ge (le_sup_left : K ≤ K ⊔ Subgroup.zpowers x) (by rw [hm, hi, pow_zero, mul_one]))
          fun h => hxK (h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
      rw [hm, hi]; refine h.trans_le ?_; rw [pow_succ p L, mul_assoc, mul_comm p]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow i.succ_ne_zero p))
    obtain ⟨v, hv, hc⟩ := ih _ hle hlt
    exact ⟨Fin.cons x v, Fin.cases hx hv, by rw [Fin.range_cons, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← sup_assoc, hc]⟩

private lemma upcount {G : Type*} [Group G] [Finite G] : Nat.card (Subgroup G) ≤
    ∏ p ∈ (Nat.card G).primeFactors, Nat.card G * (p ^ (Nat.card G).factorization p) ^ ((Nat.card G).factorization p + 1) := by
  let N := Nat.card G
  have key (p : ℕ) [hp : Fact p.Prime] (H : Subgroup G) :
      ∃ gv : G × (Fin (N.factorization p + 1) → ((default : Sylow p G) : Subgroup G)),
        Subgroup.closure (Set.range fun i => gv.1 * gv.2 i * gv.1⁻¹) = ((default : Sylow p H) : Subgroup H).map H.subtype := by
    obtain ⟨R, hR⟩ := ((default : Sylow p H).isPGroup'.map H.subtype).exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G (default : Sylow p G) R
    have hQ := Subgroup.card_map_of_injective (K := ((default : Sylow p H) : Subgroup H)) H.subtype_injective
    rw [Sylow.card_eq_multiplicity] at hQ
    obtain ⟨v, hv, e⟩ := gen hp.out _ _ hQ (N.factorization p + 1) ⊥ bot_le (by
      have := Subgroup.card_le_of_le hR; rw [Sylow.card_eq_multiplicity] at this
      simpa using this.trans_lt (Nat.pow_lt_pow_right hp.out.one_lt (lt_add_one _)))
    refine ⟨(g, fun i => ⟨g⁻¹ * v i * g, ?_⟩), by simpa [mul_assoc] using e⟩
    have := hR (hv i); rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
    simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using this
  have hf := fun p : N.primeFactors => Fact.mk (Nat.prime_of_mem_primeFactors p.2)
  choose c hc using fun (H : Subgroup G) (p : N.primeFactors) => key p.1 H
  have hs (H : Subgroup G) : (⨆ p : N.primeFactors, ((default : Sylow p.1 H) : Subgroup H).map H.subtype) = H := by
    refine Subgroup.eq_of_le_of_card_ge (iSup_le fun _ => Subgroup.map_subtype_le _)
      (Nat.le_of_dvd Nat.card_pos ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q k hq hk => ?_))
    rcases k with _ | k
    · simp
    have := Fact.mk hq
    exact (Sylow.pow_dvd_card_of_pow_dvd_card default hk).trans
      ((dvd_of_eq (Subgroup.card_map_of_injective H.subtype_injective).symm).trans
      (Subgroup.card_dvd_of_le (le_iSup (fun p : N.primeFactors => ((default : Sylow p.1 H) : Subgroup H).map H.subtype)
        ⟨q, Nat.mem_primeFactors.2 ⟨hq, (dvd_pow_self q k.succ_ne_zero).trans (hk.trans (Subgroup.card_subgroup_dvd_card H)), Nat.card_pos.ne'⟩⟩)))
  refine (Nat.card_le_card_of_injective c fun H H' e => by rw [← hs H, ← hs H']; simp only [← hc, e]).trans ?_
  rw [Nat.card_pi]; simp [Nat.card_prod, Nat.card_fun, Sylow.card_eq_multiplicity]
  exact (prod_attach _ fun p => N * (p ^ N.factorization p) ^ (N.factorization p + 1)).le

private lemma upper (n : ℕ) : log (Erdos1162.f n) ≤ #n.factorial.primeFactors * (n * log n) + 8 * n ^ 2 := by
  let F := n.factorial.primeFactors; let v p := n.factorial.factorization p
  have h : (Erdos1162.f n : ℝ) ≤ ∏ p ∈ F, ((n.factorial : ℝ) * (p ^ v p) ^ (v p + 1)) := by
    have := upcount (G := Equiv.Perm (Fin n)); simp only [Nat.card_perm, Nat.card_fin] at this; exact_mod_cast this
  refine (log_le_log (by exact_mod_cast Erdos1162.f_pos n) h).trans ?_
  rw [log_prod fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).pos; positivity]
  refine (sum_le_sum (g := fun p : ℕ => n * log n + 2 * n ^ 2 * (log p / ((p : ℝ) - 1) ^ 2)) fun p hp => ?_).trans ?_
  · obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hp; have := Fact.mk hp
    have hvR : ((p : ℝ) - 1) * v p ≤ n := by
      rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le, ← Nat.cast_mul, show v p = padicValNat p n.factorial from Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
      exact_mod_cast Nat.sub_le _ _
    have hpn : (p : ℝ) ≤ n := by exact_mod_cast (hp.dvd_factorial).1 hd
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hL := log_nonneg (by linarith : (1 : ℝ) ≤ p)
    have h0 := mul_nonneg (by linarith : (0 : ℝ) ≤ p - 1) (Nat.cast_nonneg (α := ℝ) (v p))
    have h1 : log n.factorial ≤ n * log n := by rw [← log_pow]; exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    have h2 := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul hvR hvR h0 (by positivity)) (mul_le_mul (by linarith : (p : ℝ) - 1 ≤ n) hvR h0 (by positivity))) hL
    have h3 : ((v p : ℝ) + 1) * (v p * log p) ≤ 2 * n ^ 2 * log p / (p - 1) ^ 2 := by rw [le_div_iff₀ (by nlinarith)]; linarith
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, mul_div_assoc']; push_cast; linarith
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have tele (m : ℕ) : ∑ k ∈ range (m + 2), log k / ((k : ℝ) - 1) ^ 2 + (2 * log (m + 1) + 4) / (m + 1) ≤ 4 := by
      induction m with
      | zero => norm_num [sum_range_succ]
      | succ m ih =>
        rw [sum_range_succ]; push_cast
        set x : ℝ := (m : ℝ) + 1
        have hx : 1 ≤ x := by linarith [m.cast_nonneg (α := ℝ)]
        have x0 : 0 < x := by linarith
        have hl := log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
        rw [log_div (by positivity) x0.ne', div_sub_one x0.ne', le_div_iff₀ x0] at hl
        have haux : log (x + 1) / x ^ 2 + (2 * log (x + 1) + 4) / (x + 1) ≤ (2 * log x + 4) / x := by
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) x0]
          nlinarith [mul_nonneg (sub_nonneg.2 hl) (by positivity : (0 : ℝ) ≤ 2 * x ^ 2 + x + 1),
            mul_nonneg (mul_nonneg (log_nonneg hx) x0.le) (sub_nonneg.2 hx), mul_nonneg (sub_nonneg.2 hx) (by positivity : (0 : ℝ) ≤ 2 * x + 1)]
        rw [show (m : ℝ) + 2 = x + 1 by dsimp [x]; ring, add_sub_cancel_right]; linarith
    have := tele n
    have h0 : 0 ≤ (2 * log (n + 1) + 4) / (n + 1) := div_nonneg (by linarith [log_nonneg (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]) (by positivity)
    have hsub : F ⊆ range (n + 2) := fun p hp => mem_range.2 (by have := Nat.mem_primeFactors.1 hp; have := (this.1.dvd_factorial).1 this.2.1; omega)
    have hs : ∑ p ∈ F, log p / ((p : ℝ) - 1) ^ 2 ≤ 4 :=
      (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => div_nonneg (log_natCast_nonneg k) (sq_nonneg _)).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (n : ℝ))]

private def gSub (a : ℕ) (S : Fin a → Finset (Fin a)) : Subgroup (Fin a ⊕ Fin a → ℤˣ) where
  carrier := {w | ∀ j, w (.inr j) = ∏ i ∈ S j, w (.inl i)}
  mul_mem' hu hv j := by simp [hu j, hv j, prod_mul_distrib]
  one_mem' := by simp
  inv_mem' hu j := by simp [hu j]

theorem OMA.solution : type_of% @Erdos1162.erdos_1162.variants.pyber := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hnn (n : ℕ) : 0 ≤ log (Erdos1162.f n) := log_nonneg (by exact_mod_cast Erdos1162.f_pos n)
  refine ⟨Asymptotics.IsBigO.of_bound (log 4 + 9) ?_, Asymptotics.IsBigO.of_bound (64 / log 2) ?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le one_pos), eventually_ge_atTop 2] with n h hn
    rw [Nat.floor_natCast, le_div_iff₀ (log_pos (by exact_mod_cast hn))] at h
    have hS : (#n.factorial.primeFactors : ℝ) ≤ n.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card fun p hp => by have := Nat.mem_primeFactors.1 hp; exact Nat.mem_primesLE.2 ⟨(this.1.dvd_factorial).1 this.2.1, this.1⟩
    rw [norm_of_nonneg (hnn n), norm_of_nonneg (by positivity)]
    nlinarith [upper n, mul_le_mul_of_nonneg_right hS (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (log_natCast_nonneg n)), mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  · filter_upwards [eventually_ge_atTop 8] with n hn
    have hlow : 2 ^ ((n / 4) * (n / 4)) ≤ Erdos1162.f n := by
      classical
      set a := n / 4
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Σ _ : Fin a ⊕ Fin a, ℤˣ) ≤ Fintype.card (Fin n) by simp; omega)
      have hψ : Function.Injective ((Equiv.Perm.viaEmbeddingHom e).comp ((Equiv.Perm.sigmaCongrRightHom _).comp (MonoidHom.compLeft (MulAction.toPermHom ℤˣ ℤˣ) _))) :=
        (Equiv.Perm.viaEmbeddingHom_injective e).comp (Equiv.Perm.sigmaCongrRightHom_injective.comp fun u v h => funext fun i => by simpa using Equiv.congr_fun (congrFun h i) 1)
      have hinj : Function.Injective fun S : Fin a → Finset (Fin a) => (gSub a S).map _ :=
        (Subgroup.map_injective hψ).comp fun S S' h => by
          ext j i
          have hw : (Sum.elim (fun i' => if i' = i then -1 else 1) fun j' => if i ∈ S j' then -1 else 1) ∈ gSub a S := fun j' => by simp [prod_ite_eq']
          rw [h] at hw; have := hw j; by_cases h1 : i ∈ S j <;> by_cases h2 : i ∈ S' j <;> simp_all [prod_ite_eq', (by decide : (-1 : ℤˣ) ≠ 1)]
      unfold Erdos1162.f; exact le_trans (le_of_eq (by simp [← pow_mul])) (Nat.card_le_card_of_injective _ hinj)
    rw [norm_of_nonneg (hnn n), norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hlog2]
    have h2 := log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 hlow)
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat] at h2
    have h3 : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * (n / 4))
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul h3 h3 (by positivity) (by positivity)) hlog2.le]

end
