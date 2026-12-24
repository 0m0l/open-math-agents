import OMAStatements.S_mo_404698
import Mathlib

open OMA.S_mo_404698

private lemma sq_split_eq (r k : ℕ) (hk : k ≤ r) :
    r ^ 2 = k ^ 2 + (r - k) ^ 2 + 2 * k * (r - k) := by
  zify [hk]; ring

private lemma two_mul_ge_two (a b g : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : 2 ≤ g) :
    2 ≤ 2 * a * b * (g - 1) := by
  have h1 : 1 ≤ a * b := Nat.mul_le_mul ha hb
  have h2 : 1 ≤ a * b * (g - 1) := Nat.mul_le_mul h1 (show 1 ≤ g - 1 by omega)
  calc 2 = 2 * 1 := by norm_num
    _ ≤ 2 * (a * b * (g - 1)) := Nat.mul_le_mul_left 2 h2
    _ = 2 * a * b * (g - 1) := by ring

private lemma length_le_sum (rs : List ℕ) (hpos : ∀ a ∈ rs, 1 ≤ a) : rs.length ≤ rs.sum := by
  induction rs with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have iht := ih (fun x hx => hpos x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma sumSq_le_sq_sum (rs : List ℕ) : sumSq rs ≤ rs.sum ^ 2 := by
  induction rs with
  | nil => simp [sumSq]
  | cons a t ih =>
    have h1 : sumSq (a :: t) = a ^ 2 + sumSq t := rfl
    rw [h1, List.sum_cons, add_sq]
    omega

private lemma pair_sum_le_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b - 1 ≤ a * b := by
  have h0 : 0 ≤ ((a : ℤ) - 1) * ((b : ℤ) - 1) := mul_nonneg (by omega) (by omega)
  zify [show 1 ≤ a + b by omega]
  linarith

private lemma sumSq_add_two_le (rs : List ℕ) (hpos : ∀ a ∈ rs, 1 ≤ a) (hlen : 2 ≤ rs.length) :
    sumSq rs + 2 * (rs.sum - 1) ≤ rs.sum ^ 2 := by
  have hgen : ∀ (n : ℕ) (l : List ℕ), l.length = n → 2 ≤ n → (∀ a ∈ l, 1 ≤ a) →
      sumSq l + 2 * (l.sum - 1) ≤ l.sum ^ 2 := by
    intro n
    induction n with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro l hl hm hpl
      match l with
      | [] => simp at hl
      | [_] => simp at hl; omega
      | [a, b] =>
        have ha : 1 ≤ a := hpl a (by simp)
        have hb : 1 ≤ b := hpl b (by simp)
        have hp := pair_sum_le_mul a b ha hb
        have h2p : 2 * (a + b - 1) ≤ 2 * (a * b) := Nat.mul_le_mul_left 2 hp
        simp only [sumSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [add_sq]; linarith
      | a :: b :: c :: rest =>
        have ha : 1 ≤ a := hpl a (by simp)
        have hb : 1 ≤ b := hpl b (by simp)
        have hp' : ∀ x ∈ (a + b) :: c :: rest, 1 ≤ x := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hpl x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx'))
        have hlen' : ((a + b) :: c :: rest).length = m := by
          simp only [List.length_cons] at hl ⊢; omega
        have hsub := ih ((a + b) :: c :: rest) hlen' (by simp only [List.length_cons] at hl; omega) hp'
        have hs : ((a + b) :: c :: rest).sum = (a :: b :: c :: rest).sum := by
          simp [List.sum_cons, add_assoc]
        have hq : sumSq (a :: b :: c :: rest) + 2 * a * b = sumSq ((a + b) :: c :: rest) := by
          simp only [sumSq, List.map_cons, List.sum_cons]; ring
        rw [hs] at hsub
        omega
  exact hgen rs.length rs rfl hlen hpos

private lemma poly_dim_identities (g : ℕ) (rs : List ℕ) (hg : 2 ≤ g)
    (hpos : ∀ a ∈ rs, 1 ≤ a) (hlen : 2 ≤ rs.length) :
    polyModuliDim rs g + polyStratumCodim rs g = moduliDim rs.sum g ∧
    polyFixedDetDim rs g + polyStratumCodim rs g = fixedDetDim rs.sum g := by
  have hsq_le : sumSq rs ≤ rs.sum ^ 2 := sumSq_le_sq_sum rs
  have hadd := sumSq_add_two_le rs hpos hlen
  have hsum_ge_len : rs.length ≤ rs.sum := length_le_sum rs hpos
  have hsum_ge1 : 1 ≤ rs.sum := by omega
  have hsum_sq_ge1 : 1 ≤ rs.sum ^ 2 := Nat.one_le_pow 2 rs.sum hsum_ge1
  have hlen_le : rs.length - 1 ≤ (rs.sum ^ 2 - sumSq rs) * (g - 1) := by
    have hdiff : 2 * (rs.sum - 1) ≤ rs.sum ^ 2 - sumSq rs := by omega
    have hmul : rs.sum ^ 2 - sumSq rs ≤ (rs.sum ^ 2 - sumSq rs) * (g - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hmod_sum : polyModuliDim rs g = sumSq rs * (g - 1) + rs.length := by
    clear hlen_le hlen hpos hsq_le hadd hsum_ge_len hsum_ge1 hsum_sq_ge1
    induction rs with
    | nil => simp [polyModuliDim, sumSq]
    | cons a t ih =>
      simp only [polyModuliDim, sumSq, moduliDim, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      have : (a ^ 2 + (t.map (fun x => x ^ 2)).sum) * (g - 1) =
          a ^ 2 * (g - 1) + (t.map (fun x => x ^ 2)).sum * (g - 1) := by ring
      omega
  have hfd_sum : polyFixedDetDim rs g + rs.length * (g - 1) =
      sumSq rs * (g - 1) + (rs.length - 1) * g := by
    have h1 : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
        (l.map (fun a => fixedDetDim a g)).sum + l.length * (g - 1) = sumSq l * (g - 1) := by
      intro l hl
      induction l with
      | nil => simp [sumSq]
      | cons a t ih =>
        have ha : 1 ≤ a := hl a (by simp)
        have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
        have iht := ih (fun x hx => hl x (by simp [hx]))
        simp only [fixedDetDim, sumSq, List.map_cons, List.sum_cons, List.length_cons] at iht ⊢
        zify [ha2] at iht ⊢
        linarith
    have h2 := h1 rs hpos
    simp only [polyFixedDetDim]
    omega
  constructor
  · simp only [polyStratumCodim, moduliDim]
    rw [hmod_sum]
    zify [hlen_le, hsq_le, show 1 ≤ g by omega, show 1 ≤ rs.length by omega]
    ring
  · simp only [polyStratumCodim, fixedDetDim]
    zify [hlen_le, hsq_le, hsum_sq_ge1, show 1 ≤ g by omega, show 1 ≤ rs.length by omega] at hfd_sum ⊢
    nlinarith

private lemma poly_merge_strict (g a b : ℕ) (t : List ℕ) (hg : 2 ≤ g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t.length) (hpt : ∀ x ∈ t, 1 ≤ x) :
    polyStratumCodim ((a + b) :: t) g < polyStratumCodim (a :: b :: t) g := by
  have hp_ab : ∀ x ∈ (a + b) :: t, 1 ≤ x := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hpt x hx'
  have hadd := sumSq_add_two_le ((a + b) :: t) hp_ab (by simp; omega)
  have hsum_len : ((a + b) :: t).length ≤ ((a + b) :: t).sum := length_le_sum _ hp_ab
  have hsq1 : sumSq ((a + b) :: t) ≤ ((a + b) :: t).sum ^ 2 := sumSq_le_sq_sum _
  have hsq2 : sumSq (a :: b :: t) ≤ (a :: b :: t).sum ^ 2 := sumSq_le_sq_sum _
  set S := (a :: b :: t).sum
  set q1 := sumSq ((a + b) :: t)
  set q2 := sumSq (a :: b :: t)
  have hsum_eq : ((a + b) :: t).sum = S := by simp [S, List.sum_cons, add_assoc]
  have hsumSq_eq : q2 + 2 * a * b = q1 := by
    simp only [q1, q2, sumSq, List.map_cons, List.sum_cons]; ring
  have hlen1 : t.length ≤ (S ^ 2 - q1) * (g - 1) := by
    have hdiff : 2 * (S - 1) ≤ S ^ 2 - q1 := by rw [← hsum_eq]; omega
    have hmul : S ^ 2 - q1 ≤ (S ^ 2 - q1) * (g - 1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [List.length_cons] at hsum_len; rw [hsum_eq] at hsum_len
    omega
  have h2ab : 2 ≤ 2 * a * b * (g - 1) := two_mul_ge_two a b g ha hb hg
  have hdiff_eq : S ^ 2 - q2 = (S ^ 2 - q1) + 2 * a * b := by rw [hsum_eq] at hsq1; omega
  change ( ((a + b) :: t).sum ^ 2 - q1 ) * (g - 1) - (((a + b) :: t).length - 1) <
         ( S ^ 2 - q2 ) * (g - 1) - ((a :: b :: t).length - 1)
  rw [hsum_eq, hdiff_eq, add_mul]
  have hl1 : ((a + b) :: t).length - 1 = t.length := by simp
  have hl2 : (a :: b :: t).length - 1 = t.length + 1 := by simp
  rw [hl1, hl2]
  omega

private lemma poly_codim_min (g : ℕ) (rs : List ℕ) (hg : 2 ≤ g)
    (hlen : 2 ≤ rs.length) (hpos : ∀ a ∈ rs, 1 ≤ a) :
    ssCodim rs.sum 1 g ≤ polyStratumCodim rs g ∧
    (polyStratumCodim rs g = ssCodim rs.sum 1 g ↔
      rs = [1, rs.sum - 1] ∨ rs = [rs.sum - 1, 1]) := by
  have htwo : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ssCodim (a + b) 1 g ≤ polyStratumCodim [a, b] g ∧
      (polyStratumCodim [a, b] g = ssCodim (a + b) 1 g ↔ a = 1 ∨ b = 1) := by
    intro a b ha hb
    have hpc : polyStratumCodim [a, b] g = ssCodim (a + b) a g := by
      simp only [polyStratumCodim, ssCodim, sumSq, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, add_zero]
      have hsub : (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * a * b := by
        rw [add_sq]; omega
      rw [hsub, show a + b - a = b by omega]
    rw [hpc]
    have hmin_ab : a + b - 1 ≤ a * b := pair_sum_le_mul a b ha hb
    have hle : ssCodim (a + b) 1 g ≤ ssCodim (a + b) a g := by
      simp only [ssCodim, show a + b - a = b by omega]
      have hmul : 2 * 1 * (a + b - 1) * (g - 1) ≤ 2 * a * b * (g - 1) := by
        have := Nat.mul_le_mul_right (g - 1) (Nat.mul_le_mul_left 2 hmin_ab)
        simpa [mul_assoc] using this
      omega
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      simp only [ssCodim, show a + b - a = b by omega] at heq
      have h2l : 2 ≤ 2 * 1 * (a + b - 1) * (g - 1) := two_mul_ge_two 1 (a + b - 1) g le_rfl (by omega) hg
      have h2r : 2 ≤ 2 * a * b * (g - 1) := two_mul_ge_two a b g ha hb hg
      have heq_mul : (a + b - 1) * (g - 1) = (a * b) * (g - 1) := by
        zify [show 1 ≤ 2 * 1 * (a + b - 1) * (g - 1) by omega,
              show 1 ≤ 2 * a * b * (g - 1) by omega] at heq
        nlinarith
      have hpeq : a + b - 1 = a * b := Nat.eq_of_mul_eq_mul_right (by omega) heq_mul
      have hprod : ((a : ℤ) - 1) * ((b : ℤ) - 1) = 0 := by
        zify [show 1 ≤ a + b by omega] at hpeq; linarith
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · simp only [ssCodim]
      · simp only [ssCodim, show a + 1 - 1 = a by omega, show a + 1 - a = 1 by omega]; ring_nf
  have hstrict : ∀ (n : ℕ) (l : List ℕ), l.length = n → 3 ≤ n → (∀ a ∈ l, 1 ≤ a) →
      ssCodim l.sum 1 g < polyStratumCodim l g := by
    intro n
    induction n with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro l hl hm hpl
      match l with
      | [] => simp at hl
      | [_] => simp at hl; omega
      | [_, _] => simp at hl; omega
      | a :: b :: c :: rest =>
        have ha : 1 ≤ a := hpl a (by simp)
        have hb : 1 ≤ b := hpl b (by simp)
        have hp_rest : ∀ x ∈ c :: rest, 1 ≤ x :=
          fun x hx => hpl x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
        have hmerge := poly_merge_strict g a b (c :: rest) hg ha hb (by simp) hp_rest
        have hsum_eq : ((a + b) :: c :: rest).sum = (a :: b :: c :: rest).sum := by
          simp [List.sum_cons, add_assoc]
        have hp' : ∀ x ∈ (a + b) :: c :: rest, 1 ≤ x := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hp_rest x hx'
        by_cases h3 : m = 2
        · have hrest_nil : rest = [] := by
            simp only [List.length_cons] at hl; cases rest with
            | nil => rfl
            | cons _ _ => simp only [List.length_cons] at hl; omega
          subst hrest_nil
          have hc : 1 ≤ c := hpl c (by simp)
          have hbase := (htwo (a + b) c (by omega) hc).1
          rw [← hsum_eq]
          exact lt_of_le_of_lt (by simpa [List.sum_cons] using hbase) hmerge
        · have hlen_m : ((a + b) :: c :: rest).length = m := by
            simp only [List.length_cons] at hl ⊢; omega
          have hlt := ih ((a + b) :: c :: rest) hlen_m (by omega) hp'
          rw [← hsum_eq]
          exact lt_trans hlt hmerge
  match rs with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [a, b] =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    obtain ⟨hle, hiff⟩ := htwo a b ha hb
    refine ⟨by simpa [List.sum_cons] using hle, ?_⟩
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [hiff]
    constructor
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
    · rintro (heq | heq)
      · left; simpa using congrArg List.head? heq
      · right
        have h2 := congrArg (fun l => l.getD 1 0) heq
        simpa using h2
  | a :: b :: c :: rest =>
    have hlt := hstrict (a :: b :: c :: rest).length (a :: b :: c :: rest) rfl (by simp) hpos
    refine ⟨le_of_lt hlt, ?_⟩
    constructor
    · intro heq; exact absurd heq (ne_of_gt hlt)
    · rintro (heq | heq) <;> simp at heq

private lemma sameSlope_iff_dvd (r : ℕ) (d : ℤ) (hr : 2 ≤ r) (k : ℕ) :
    (∃ d₁ : ℤ, sameSlope r d k d₁) ↔ (r / Nat.gcd r d.natAbs) ∣ k := by
  set g := Nat.gcd r d.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set m := r / g
  have hm_eq : m * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r d.natAbs)
  have hg_dvd_d : g ∣ d.natAbs := Nat.gcd_dvd_right r d.natAbs
  have hm_cop : Nat.Coprime m (d.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · rintro ⟨d₁, hd₁⟩
    simp only [sameSlope] at hd₁
    have hdvd_z : (r : ℤ) ∣ d * (k : ℤ) := ⟨d₁, by linarith⟩
    have hdvd_n : r ∣ d.natAbs * k := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd_z
      simpa [Int.natAbs_mul] using h
    rw [← hm_eq, show d.natAbs * k = g * ((d.natAbs / g) * k) by
      rw [← mul_assoc, Nat.mul_div_cancel' hg_dvd_d], mul_comm m g] at hdvd_n
    exact hm_cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_n)
  · rintro ⟨j, rfl⟩
    obtain ⟨d', hd'⟩ := Int.dvd_natAbs.mp (by exact_mod_cast hg_dvd_d : (g : ℤ) ∣ (d.natAbs : ℤ))
    refine ⟨d' * (j : ℤ), ?_⟩
    simp only [sameSlope]
    have hr_z : (r : ℤ) = (m : ℤ) * (g : ℤ) := by exact_mod_cast hm_eq.symm
    rw [hd', hr_z]; push_cast; ring

private lemma schur_slope_stable (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (deg : Submodule k V → ℤ)
    (hadd : ∀ f : V →ₗ[k] V, deg (LinearMap.ker f) + deg (LinearMap.range f) = deg ⊤)
    (hstab : ∀ W : Submodule k V, W ≠ ⊥ → W ≠ ⊤ →
      deg W * (Module.finrank k V : ℤ) < deg ⊤ * (Module.finrank k W : ℤ)) :
    (∀ f : V →ₗ[k] V, f ≠ 0 → Function.Bijective f) ∧
    (IsAlgClosed k → 0 < Module.finrank k V → ∀ f : V →ₗ[k] V, ∃ c : k, f = c • LinearMap.id) := by
  have hbij : ∀ f : V →ₗ[k] V, f ≠ 0 → Function.Bijective f := by
    intro f hf
    have hr_ne_bot : LinearMap.range f ≠ ⊥ := by
      intro hbot; apply hf; ext v
      have hv : f v ∈ LinearMap.range f := ⟨v, rfl⟩
      rw [hbot] at hv; exact hv
    have hker_eq_bot : LinearMap.ker f = ⊥ := by
      by_contra hk_ne_bot
      have hk_ne_top : LinearMap.ker f ≠ ⊤ := by
        intro htop; apply hf; ext v
        have hv : v ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
        exact hv
      have hr_ne_top : LinearMap.range f ≠ ⊤ := by
        intro htop
        have hrk : Module.finrank k (LinearMap.range f) = Module.finrank k V := by
          rw [htop, finrank_top]
        have hsum := LinearMap.finrank_range_add_finrank_ker f
        exact hk_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
      have h1 := hstab (LinearMap.ker f) hk_ne_bot hk_ne_top
      have h2 := hstab (LinearMap.range f) hr_ne_bot hr_ne_top
      have hda := hadd f
      have hra : (Module.finrank k (LinearMap.range f) : ℤ) +
          (Module.finrank k (LinearMap.ker f) : ℤ) = (Module.finrank k V : ℤ) := by
        exact_mod_cast LinearMap.finrank_range_add_finrank_ker f
      have hsum_lt : (deg (LinearMap.ker f) + deg (LinearMap.range f)) *
          (Module.finrank k V : ℤ) < deg ⊤ * ((Module.finrank k (LinearMap.ker f) : ℤ) +
          (Module.finrank k (LinearMap.range f) : ℤ)) := by linarith
      rw [hda, add_comm (Module.finrank k (LinearMap.ker f) : ℤ), hra] at hsum_lt
      exact lt_irrefl _ hsum_lt
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker_eq_bot
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  refine ⟨hbij, ?_⟩
  intro hclosed hdim f
  haveI : IsAlgClosed k := hclosed
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  by_contra hne
  let hmap : V →ₗ[k] V := f - c • LinearMap.id
  have hb := hbij hmap (sub_ne_zero.mpr hne)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hker : hmap v = 0 := by
    change f v - c • v = 0
    exact sub_eq_zero.mpr hv.apply_eq_smul
  exact hv.2 (hb.1 (by simpa using hker))

theorem OMA.solution : type_of% @OMA.S_mo_404698.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, schur_slope_stable⟩
  · intro g r k hg hr hk0 hkr
    have hsq := sq_split_eq r k (le_of_lt hkr)
    have h1 : 2 ≤ 2 * k * (r - k) * (g - 1) := two_mul_ge_two k (r - k) g hk0 (by omega) hg
    have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
    have hrk2 : 1 ≤ (r - k) ^ 2 := Nat.one_le_pow 2 (r - k) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [splitStratumDim, moduliDim, ssCodim]
      zify [show 1 ≤ 2 * k * (r - k) * (g - 1) by omega, show 1 ≤ g by omega, le_of_lt hkr]
      zify [le_of_lt hkr] at hsq
      nlinarith
    · simp only [fixedDetSplitDim, fixedDetDim, ssCodim]
      zify [show 1 ≤ 2 * k * (r - k) * (g - 1) by omega, show 1 ≤ g by omega, hr2, hk2, hrk2, le_of_lt hkr]
      zify [le_of_lt hkr] at hsq
      nlinarith
    · simp only [ssCodim]
      rw [show r - (r - k) = k by omega]; ring_nf
    · simp only [ssCodim]; omega
  · intro g rs hg hlen hpos
    have ⟨hd1, hd2⟩ := poly_dim_identities g rs hg hpos hlen
    have ⟨hm1, hm2⟩ := poly_codim_min g rs hg hlen hpos
    exact ⟨hd1, hd2, hm1, hm2⟩
  · intro g r k hg hr hk0 hkr
    have hprod : 1 ≤ k * (r - k) := Nat.mul_le_mul (show 1 ≤ k by omega) (show 1 ≤ r - k by omega)
    have h2 : 2 ≤ k * (r - k) * (g - 1) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ (k * (r - k)) * (g - 1) := Nat.mul_le_mul hprod (by omega)
    simp only [ssCodim]
    have h4 : 4 ≤ 2 * k * (r - k) * (g - 1) := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ 2 * (k * (r - k) * (g - 1)) := Nat.mul_le_mul_left 2 h2
        _ = 2 * k * (r - k) * (g - 1) := by ring
    omega
  · intro r k hr hk0 hkr
    have hprod : 2 ≤ k * (r - k) := by
      by_cases h1 : k = 1
      · subst h1; omega
      · have h2 : 2 ≤ k * 1 := by omega
        exact le_trans h2 (Nat.mul_le_mul_left k (by omega))
    simp only [ssCodim]
    have h2 : 2 * k * (r - k) * (2 - 1) = 2 * (k * (r - k)) := by ring
    rw [h2]; omega
  · decide
  · intro r d hr
    set g := Nat.gcd r d.natAbs
    set m := r / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hm_eq : m * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r d.natAbs)
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left r d.natAbs)) hg_pos
    refine ⟨sameSlope_iff_dvd r d hr, ?_, ?_, ?_⟩
    · intro hcop k d₁ hk0 hkr hs
      have hdvd : m ∣ k := (sameSlope_iff_dvd r d hr k).mp ⟨d₁, hs⟩
      have hm_r : m = r := by simp [m, g, hcop.gcd_eq_one]
      rw [hm_r] at hdvd
      exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hkr)
    · constructor
      · intro hg2
        have hmr : m < r := by
          rw [← hm_eq]
          exact lt_of_lt_of_le (by omega : m < m * 2) (Nat.mul_le_mul_left m hg2)
        exact ⟨m, hm_pos, hmr, (sameSlope_iff_dvd r d hr m).mpr (dvd_refl m)⟩
      · rintro ⟨k, hk0, hkr, d₁, hs⟩
        have hdvd : m ∣ k := (sameSlope_iff_dvd r d hr k).mp ⟨d₁, hs⟩
        have hmr : m < r := lt_of_le_of_lt (Nat.le_of_dvd hk0 hdvd) hkr
        by_contra hlt
        have hg1 : g = 1 := by omega
        have : m = r := by simp [m, hg1]
        omega
    · intro k d₁ g₀ hk0 hkr hs hg₀
      have hdvd : m ∣ k := (sameSlope_iff_dvd r d hr k).mp ⟨d₁, hs⟩
      obtain ⟨j, rfl⟩ := hdvd
      obtain ⟨q, hq⟩ := show m ∣ r from ⟨g, hm_eq.symm⟩
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hk0)
      have hjq : j < q := Nat.lt_of_mul_lt_mul_left (hq ▸ hkr)
      have hprod : m * (r - m) ≤ (m * j) * (r - m * j) := by
        rw [hq]
        have h1 : m * q - m = m * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        have h2 : m * q - m * j = m * (q - j) := by rw [Nat.mul_sub_left_distrib]
        rw [h1, h2]
        have hqmin : q - 1 ≤ j * (q - j) := by
          zify [show 1 ≤ q by omega, le_of_lt hjq]; nlinarith
        calc m * (m * (q - 1)) = m * m * (q - 1) := by ring
          _ ≤ m * m * (j * (q - j)) := Nat.mul_le_mul_left (m * m) hqmin
          _ = m * j * (m * (q - j)) := by ring
      have hmul : 2 * m * (r - m) * (g₀ - 1) ≤ 2 * (m * j) * (r - m * j) * (g₀ - 1) := by
        have := Nat.mul_le_mul_right (g₀ - 1) (Nat.mul_le_mul_left 2 hprod)
        simpa [mul_assoc] using this
      exact Nat.sub_le_sub_right hmul 1
