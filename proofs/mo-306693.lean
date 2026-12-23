import OMAStatements.S_mo_306693
import Mathlib

namespace OMA.P_mo_306693

open CategoryTheory CategoryTheory.Abelian

private abbrev intSub : Submodule ℤ ℚ :=
  LinearMap.range (Int.castAddHom ℚ).toIntLinearMap

private abbrev QModZ : Type := ℚ ⧸ intSub

private lemma mem_intSub_iff (q : ℚ) : q ∈ intSub ↔ ∃ z : ℤ, (z : ℚ) = q := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩; exact ⟨z, hz⟩

/-- Recursive sequence `s_b : ℕ → ℚ` with `s_b 0 = s_b 1 = 0` and
`(n + 2) * s_b (n + 2) = s_b (n + 1) + (if b n then 1 else 0)`. -/
private def seqQ (b : ℕ → Bool) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | n + 2 => (seqQ b (n + 1) + if b n then 1 else 0) / (n + 2 : ℚ)

private lemma seqQ_step_mul (b : ℕ → Bool) (n : ℕ) :
    ((n + 2 : ℚ) * seqQ b (n + 2)) - seqQ b (n + 1) = if b n then 1 else 0 := by
  have hne : (n + 2 : ℚ) ≠ 0 := by positivity
  simp only [seqQ]
  field_simp [hne]
  ring

private lemma seqQ_step_sub_mem (b : ℕ → Bool) (n : ℕ) :
    ((n + 2 : ℕ) : ℚ) * seqQ b (n + 2) - seqQ b (n + 1) ∈ intSub := by
  rw [mem_intSub_iff]
  have h := seqQ_step_mul b n
  push_cast
  rw [h]
  by_cases hb : b n
  · refine ⟨1, by simp [hb]⟩
  · refine ⟨0, by simp [hb]⟩

private lemma seqQ_compat (b : ℕ → Bool) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ((Nat.factorial m / Nat.factorial n : ℕ) : ℚ) * seqQ b m - seqQ b n ∈ intSub := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq
      have hpos : 0 < Nat.factorial (m + 1) := Nat.factorial_pos _
      rw [Nat.div_self hpos]
      simp
    · have hle : n ≤ m := by omega
      have hm1 : 1 ≤ m := by omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hdvd : Nat.factorial n ∣ Nat.factorial (k + 1) := Nat.factorial_dvd_factorial hle
      have hdiv_step : Nat.factorial (k + 2) / Nat.factorial n =
          (k + 2) * (Nat.factorial (k + 1) / Nat.factorial n) := by
        rw [Nat.factorial_succ (k + 1)]
        exact Nat.mul_div_assoc (k + 2) hdvd
      rw [hdiv_step]
      have hstep := seqQ_step_sub_mem b k
      have hprev := ih hle
      have hrew : (((k + 2) * (Nat.factorial (k + 1) / Nat.factorial n) : ℕ) : ℚ) * seqQ b (k + 2) - seqQ b n =
          ((Nat.factorial (k + 1) / Nat.factorial n : ℕ) : ℚ) *
            (((k + 2 : ℕ) : ℚ) * seqQ b (k + 2) - seqQ b (k + 1)) +
          (((Nat.factorial (k + 1) / Nat.factorial n : ℕ) : ℚ) * seqQ b (k + 1) - seqQ b n) := by
        rw [Nat.cast_mul]; ring
      rw [hrew]
      refine intSub.add_mem ?_ hprev
      have hsmul : ((Nat.factorial (k + 1) / Nat.factorial n : ℕ) : ℚ) *
          (((k + 2 : ℕ) : ℚ) * seqQ b (k + 2) - seqQ b (k + 1)) =
          ((Nat.factorial (k + 1) / Nat.factorial n : ℕ) : ℤ) •
            (((k + 2 : ℕ) : ℚ) * seqQ b (k + 2) - seqQ b (k + 1)) := by
        rw [zsmul_eq_mul, Int.cast_natCast]
      rw [hsmul]
      exact intSub.smul_mem _ hstep

private lemma mk_eq_of_rep (b : ℕ → Bool) {z₁ z₂ : ℤ} {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (heq : (z₁ : ℚ) / (Nat.factorial n₁ : ℚ) = (z₂ : ℚ) / (Nat.factorial n₂ : ℚ)) :
    Submodule.Quotient.mk (p := intSub) ((z₁ : ℚ) * seqQ b n₁) =
    Submodule.Quotient.mk (p := intSub) ((z₂ : ℚ) * seqQ b n₂) := by
  set m := max n₁ n₂ with hm
  have h1 : n₁ ≤ m := le_max_left n₁ n₂
  have h2 : n₂ ≤ m := le_max_right n₁ n₂
  have hc1 := seqQ_compat b hn₁ h1
  have hc2 := seqQ_compat b hn₂ h2
  have hdvd1 : Nat.factorial n₁ ∣ Nat.factorial m := Nat.factorial_dvd_factorial h1
  have hdvd2 : Nat.factorial n₂ ∣ Nat.factorial m := Nat.factorial_dvd_factorial h2
  have hf1 : (Nat.factorial n₁ : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n₁).ne'
  have hf2 : (Nat.factorial n₂ : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n₂).ne'
  have hfm : (Nat.factorial m : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hq1 : ((Nat.factorial m / Nat.factorial n₁ : ℕ) : ℚ) * (Nat.factorial n₁ : ℚ) = (Nat.factorial m : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd1
  have hq2 : ((Nat.factorial m / Nat.factorial n₂ : ℕ) : ℚ) * (Nat.factorial n₂ : ℚ) = (Nat.factorial m : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd2
  have hz_eq : (z₁ : ℚ) * ((Nat.factorial m / Nat.factorial n₁ : ℕ) : ℚ) =
      (z₂ : ℚ) * ((Nat.factorial m / Nat.factorial n₂ : ℕ) : ℚ) := by
    have hmul := congrArg (fun x : ℚ => x * (Nat.factorial m : ℚ)) heq
    simp only [div_mul_eq_mul_div] at hmul
    have hlhs : (z₁ : ℚ) * (Nat.factorial m : ℚ) / (Nat.factorial n₁ : ℚ) =
        (z₁ : ℚ) * ((Nat.factorial m / Nat.factorial n₁ : ℕ) : ℚ) := by
      rw [← hq1]; field_simp [hf1]
    have hrhs : (z₂ : ℚ) * (Nat.factorial m : ℚ) / (Nat.factorial n₂ : ℚ) =
        (z₂ : ℚ) * ((Nat.factorial m / Nat.factorial n₂ : ℕ) : ℚ) := by
      rw [← hq2]; field_simp [hf2]
    rw [hlhs, hrhs] at hmul
    exact hmul
  apply (Submodule.Quotient.eq intSub).mpr
  have hdiff : (z₁ : ℚ) * seqQ b n₁ - (z₂ : ℚ) * seqQ b n₂ =
      z₂ • (((Nat.factorial m / Nat.factorial n₂ : ℕ) : ℚ) * seqQ b m - seqQ b n₂) -
      z₁ • (((Nat.factorial m / Nat.factorial n₁ : ℕ) : ℚ) * seqQ b m - seqQ b n₁) := by
    simp only [zsmul_eq_mul]
    linarith [congrArg (fun x : ℚ => x * seqQ b m) hz_eq]
  rw [hdiff]
  exact intSub.sub_mem (intSub.smul_mem z₂ hc2) (intSub.smul_mem z₁ hc1)

private noncomputable def phiFun (b : ℕ → Bool) (q : ℚ) : QModZ :=
  Submodule.Quotient.mk (p := intSub)
    (((q.num * (Nat.factorial (q.den - 1) : ℤ) : ℤ) : ℚ) * seqQ b q.den)

private lemma phiFun_eq_of_rep (b : ℕ → Bool) (q : ℚ) (z : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (heq : q = (z : ℚ) / (Nat.factorial n : ℚ)) :
    phiFun b q = Submodule.Quotient.mk (p := intSub) ((z : ℚ) * seqQ b n) := by
  have hd_pos : 1 ≤ q.den := Nat.succ_le_of_lt q.pos
  have hf_eq : (Nat.factorial q.den : ℚ) = (q.den : ℚ) * (Nat.factorial (q.den - 1) : ℚ) := by
    obtain ⟨k, hk⟩ : ∃ k, q.den = k + 1 := ⟨q.den - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hq_rep : q = ((q.num * (Nat.factorial (q.den - 1) : ℤ) : ℤ) : ℚ) / (Nat.factorial q.den : ℚ) := by
    have hd_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hfm_ne : (Nat.factorial (q.den - 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [hf_eq]; push_cast
    rw [mul_div_mul_right _ _ hfm_ne]
    exact q.num_div_den.symm
  exact mk_eq_of_rep b hd_pos hn (hq_rep.symm.trans heq)

private noncomputable def phiHom (b : ℕ → Bool) : ℚ →ₗ[ℤ] QModZ where
  toFun := phiFun b
  map_add' q₁ q₂ := by
    set n₁ := q₁.den
    set n₂ := q₂.den
    set m := max n₁ n₂
    have hm : 1 ≤ m := le_trans (Nat.succ_le_of_lt q₁.pos) (le_max_left n₁ n₂)
    have h1 : n₁ ≤ m := le_max_left n₁ n₂
    have h2 : n₂ ≤ m := le_max_right n₁ n₂
    have hc1 : (Nat.factorial (n₁ - 1) : ℕ) * n₁ = Nat.factorial n₁ := by
      obtain ⟨k, hk⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by have := q₁.pos; omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]
    have hc2 : (Nat.factorial (n₂ - 1) : ℕ) * n₂ = Nat.factorial n₂ := by
      obtain ⟨k, hk⟩ : ∃ k, n₂ = k + 1 := ⟨n₂ - 1, by have := q₂.pos; omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]
    set z₁ : ℤ := q₁.num * ((Nat.factorial m / n₁ : ℕ) : ℤ)
    set z₂ : ℤ := q₂.num * ((Nat.factorial m / n₂ : ℕ) : ℤ)
    have hd1 : n₁ ∣ Nat.factorial m := dvd_trans (⟨Nat.factorial (n₁ - 1), by rw [mul_comm, hc1]⟩) (Nat.factorial_dvd_factorial h1)
    have hd2 : n₂ ∣ Nat.factorial m := dvd_trans (⟨Nat.factorial (n₂ - 1), by rw [mul_comm, hc2]⟩) (Nat.factorial_dvd_factorial h2)
    have hq1 : q₁ = (z₁ : ℚ) / (Nat.factorial m : ℚ) := by
      have hmul : ((Nat.factorial m / n₁ : ℕ) : ℚ) * (n₁ : ℚ) = (Nat.factorial m : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hd1
      have hne_d : ((Nat.factorial m / n₁ : ℕ) : ℚ) ≠ 0 := by
        have hpos : 0 < Nat.factorial m / n₁ := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos m) hd1) q₁.pos
        exact_mod_cast hpos.ne'
      rw [← hmul, show (z₁ : ℚ) = (q₁.num : ℚ) * ((Nat.factorial m / n₁ : ℕ) : ℚ) from by
        simp only [z₁, Int.cast_mul, Int.cast_natCast]]
      rw [mul_comm ((Nat.factorial m / n₁ : ℕ) : ℚ) (n₁ : ℚ), mul_div_mul_right _ _ hne_d]
      exact q₁.num_div_den.symm
    have hq2 : q₂ = (z₂ : ℚ) / (Nat.factorial m : ℚ) := by
      have hmul : ((Nat.factorial m / n₂ : ℕ) : ℚ) * (n₂ : ℚ) = (Nat.factorial m : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hd2
      have hne_d : ((Nat.factorial m / n₂ : ℕ) : ℚ) ≠ 0 := by
        have hpos : 0 < Nat.factorial m / n₂ := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos m) hd2) q₂.pos
        exact_mod_cast hpos.ne'
      rw [← hmul, show (z₂ : ℚ) = (q₂.num : ℚ) * ((Nat.factorial m / n₂ : ℕ) : ℚ) from by
        simp only [z₂, Int.cast_mul, Int.cast_natCast]]
      rw [mul_comm ((Nat.factorial m / n₂ : ℕ) : ℚ) (n₂ : ℚ), mul_div_mul_right _ _ hne_d]
      exact q₂.num_div_den.symm
    have hq12 : q₁ + q₂ = ((z₁ + z₂ : ℤ) : ℚ) / (Nat.factorial m : ℚ) := by
      rw [hq1, hq2]; push_cast; ring
    rw [phiFun_eq_of_rep b (q₁ + q₂) (z₁ + z₂) m hm hq12,
      phiFun_eq_of_rep b q₁ z₁ m hm hq1,
      phiFun_eq_of_rep b q₂ z₂ m hm hq2]
    change Submodule.Quotient.mk (p := intSub) (((z₁ + z₂ : ℤ) : ℚ) * seqQ b m) =
      Submodule.Quotient.mk (p := intSub) ((z₁ : ℚ) * seqQ b m + (z₂ : ℚ) * seqQ b m)
    congr 1; push_cast; ring
  map_smul' c q := by
    have hd : 1 ≤ q.den := Nat.succ_le_of_lt q.pos
    have hq : q = ((q.num * (Nat.factorial (q.den - 1) : ℤ) : ℤ) : ℚ) / (Nat.factorial q.den : ℚ) := by
      have hf_eq : (Nat.factorial q.den : ℚ) = (q.den : ℚ) * (Nat.factorial (q.den - 1) : ℚ) := by
        obtain ⟨k, hk⟩ : ∃ k, q.den = k + 1 := ⟨q.den - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
      have hfm : (Nat.factorial (q.den - 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      rw [hf_eq]; push_cast; rw [mul_div_mul_right _ _ hfm]; exact q.num_div_den.symm
    have hcq : c • q = ((c * (q.num * (Nat.factorial (q.den - 1) : ℤ)) : ℤ) : ℚ) / (Nat.factorial q.den : ℚ) := by
      rw [zsmul_eq_mul]
      calc (c : ℚ) * q = (c : ℚ) * (((q.num * (Nat.factorial (q.den - 1) : ℤ) : ℤ) : ℚ) / (Nat.factorial q.den : ℚ)) := by
            congr 1
        _ = ((c * (q.num * (Nat.factorial (q.den - 1) : ℤ)) : ℤ) : ℚ) / (Nat.factorial q.den : ℚ) := by
            push_cast; ring
    rw [phiFun_eq_of_rep b (c • q) (c * (q.num * (Nat.factorial (q.den - 1) : ℤ))) q.den hd hcq,
      phiFun_eq_of_rep b q (q.num * (Nat.factorial (q.den - 1) : ℤ)) q.den hd hq]
    change Submodule.Quotient.mk (p := intSub)
        (((c * (q.num * (Nat.factorial (q.den - 1) : ℤ)) : ℤ) : ℚ) * seqQ b q.den) =
      Submodule.Quotient.mk (p := intSub)
        (c • (((q.num * (Nat.factorial (q.den - 1) : ℤ) : ℤ) : ℚ) * seqQ b q.den))
    congr 1; simp [zsmul_eq_mul]; ring

private lemma phiHom_injective : Function.Injective phiHom := by
  intro b₁ b₂ h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hseq : seqQ b₁ (n + 1) = seqQ b₂ (n + 1) := by
      have hrec : ∀ k ≤ n, seqQ b₁ (k + 1) = seqQ b₂ (k + 1) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [seqQ]
          rw [ihk (by omega), ih k (by omega)]
      exact hrec n le_rfl
    have heval := congrArg (fun φ : ℚ →ₗ[ℤ] QModZ => φ (1 / (Nat.factorial (n + 2) : ℚ))) h
    have h1 := phiFun_eq_of_rep b₁ (1 / (Nat.factorial (n + 2) : ℚ)) 1 (n + 2) (by omega) (by simp)
    have h2 := phiFun_eq_of_rep b₂ (1 / (Nat.factorial (n + 2) : ℚ)) 1 (n + 2) (by omega) (by simp)
    change phiFun b₁ _ = phiFun b₂ _ at heval
    rw [h1, h2] at heval
    have hmem : seqQ b₁ (n + 2) - seqQ b₂ (n + 2) ∈ intSub := by
      have := (Submodule.Quotient.eq intSub).mp heval
      simpa using this
    rcases (mem_intSub_iff _).mp hmem with ⟨z, hz⟩
    have hdiff : seqQ b₁ (n + 2) - seqQ b₂ (n + 2) =
        ((if b₁ n then (1 : ℚ) else 0) - (if b₂ n then (1 : ℚ) else 0)) / (n + 2 : ℚ) := by
      simp only [seqQ, hseq]; ring
    rw [hdiff] at hz
    cases hb1 : b₁ n <;> cases hb2 : b₂ n
    · rfl
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, zero_sub] at hz
      have hmul : (z : ℚ) * (n + 2 : ℚ) = -1 := by
        have hne : (n + 2 : ℚ) ≠ 0 := by positivity
        field_simp [hne] at hz; linarith
      have hzi : z * (n + 2 : ℤ) = -1 := by exact_mod_cast hmul
      have hdvd : (n + 2 : ℤ) ∣ 1 := ⟨-z, by linarith⟩
      have hle : (n + 2 : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      omega
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, sub_zero] at hz
      have hmul : (z : ℚ) * (n + 2 : ℚ) = 1 := by
        have hne : (n + 2 : ℚ) ≠ 0 := by positivity
        field_simp [hne] at hz; linarith
      have hzi : z * (n + 2 : ℤ) = 1 := by exact_mod_cast hmul
      have hdvd : (n + 2 : ℤ) ∣ 1 := ⟨z, by linarith⟩
      have hle : (n + 2 : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      omega
    · rfl

private lemma not_countable_Q_to_QModZ : ¬ Countable (ℚ →ₗ[ℤ] QModZ) := by
  intro hc
  have : Countable (ℕ → Bool) := Function.Injective.countable phiHom_injective
  have hnc : ¬ Countable (ℕ → Bool) := by
    intro h
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    have : ∃ g : ℕ → Bool, ∀ n, g ≠ f n := ⟨fun n => !(f n n), fun n heq => by
      have := congrFun heq n
      cases f n n <;> simp at this⟩
    rcases this with ⟨g, hg⟩
    rcases hf g with ⟨n, hn⟩
    exact hg n hn.symm
  exact hnc this

private lemma countable_Q_end : Countable (ℚ →ₗ[ℤ] ℚ) := by
  refine Function.Injective.countable (f := fun φ : ℚ →ₗ[ℤ] ℚ => φ 1) ?_
  intro φ ψ h
  change φ 1 = ψ 1 at h
  apply LinearMap.ext; intro q
  have hq : ∀ (θ : ℚ →ₗ[ℤ] ℚ), θ q = q * θ 1 := by
    intro θ
    have hd_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hrel : (q.den : ℤ) • q = q.num • (1 : ℚ) := by
      simp only [zsmul_eq_mul, Int.cast_natCast, mul_one]
      have hnd := q.num_div_den
      have := congrArg (fun x : ℚ => (q.den : ℚ) * x) hnd
      field_simp [hd_ne] at this
      linarith
    have hd := congrArg θ hrel
    rw [map_zsmul, map_zsmul] at hd
    simp only [zsmul_eq_mul, Int.cast_natCast] at hd
    have heq : θ q = (q.num : ℚ) / (q.den : ℚ) * θ 1 := by
      field_simp [hd_ne]; linarith
    rw [heq, q.num_div_den]
  rw [hq φ, hq ψ, h]

private lemma not_countable_ext1 :
    ¬ Countable (Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1) := by
  let S : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk
      (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap)
      (ModuleCat.ofHom (Submodule.mkQ intSub))
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro z
        change Submodule.Quotient.mk (p := intSub) (z : ℚ) = 0
        exact (Submodule.Quotient.mk_eq_zero intSub).mpr ⟨z, rfl⟩)
  have hmono : Mono S.f := by
    rw [ModuleCat.mono_iff_injective]
    exact Int.cast_injective
  have hepi : Epi S.g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective intSub
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro q hq
    have hm : q ∈ intSub := (Submodule.Quotient.mk_eq_zero intSub).mp hq
    rcases (mem_intSub_iff q).mp hm with ⟨z, hz⟩
    exact ⟨z, hz⟩
  have hS : S.ShortExact := { exact := hexact, mono_f := hmono, epi_g := hepi }
  let δ : (ℚ →ₗ[ℤ] QModZ) → Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1 :=
    fun φ => (Ext.mk₀ (ModuleCat.ofHom φ)).comp hS.extClass (zero_add 1)
  have hδ_sub : ∀ φ ψ : ℚ →ₗ[ℤ] QModZ, δ φ = δ ψ →
      ∃ α : ℚ →ₗ[ℤ] ℚ, φ = ψ + (Submodule.mkQ intSub).comp α := by
    intro φ ψ heq
    have h0 : (Ext.mk₀ (ModuleCat.ofHom (φ - ψ))).comp hS.extClass (zero_add 1) = 0 := by
      have hsub : ModuleCat.ofHom (φ - ψ) = ModuleCat.ofHom φ - ModuleCat.ofHom ψ := rfl
      rw [hsub, sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr heq
    rcases Ext.covariant_sequence_exact₃ (ModuleCat.of ℤ ℚ) hS
        (Ext.mk₀ (ModuleCat.ofHom (φ - ψ))) (zero_add 1) h0 with ⟨x₂, hx₂⟩
    rcases (Ext.mk₀_bijective (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℚ)).2 x₂ with ⟨αm, rfl⟩
    rw [Ext.mk₀_comp_mk₀] at hx₂
    have hcomp : αm ≫ S.g = ModuleCat.ofHom (φ - ψ) :=
      (Ext.mk₀_bijective (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ QModZ)).1 hx₂
    refine ⟨αm.hom, ?_⟩
    apply LinearMap.ext; intro q
    have hq := congrArg (fun m : ModuleCat.of ℤ ℚ ⟶ ModuleCat.of ℤ QModZ => m.hom q) hcomp
    change Submodule.mkQ intSub (αm.hom q) = φ q - ψ q at hq
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hq]
    abel
  intro hcext
  have _ := hcext
  have _ := countable_Q_end
  have hfiber : ∀ y : Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1,
      Set.Countable {φ : ℚ →ₗ[ℤ] QModZ | δ φ = y} := by
    intro y
    by_cases hne : ∃ ψ : ℚ →ₗ[ℤ] QModZ, δ ψ = y
    · rcases hne with ⟨ψ, hψ⟩
      have hsub : {φ : ℚ →ₗ[ℤ] QModZ | δ φ = y} ⊆
          Set.range (fun α : ℚ →ₗ[ℤ] ℚ => ψ + (Submodule.mkQ intSub).comp α) := by
        intro φ hφ
        rcases hδ_sub φ ψ (hφ.trans hψ.symm) with ⟨α, hα⟩
        exact ⟨α, hα.symm⟩
      exact (Set.countable_range _).mono hsub
    · have hemp : {φ : ℚ →ₗ[ℤ] QModZ | δ φ = y} = ∅ := by
        ext φ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hφ; exact hne ⟨φ, hφ⟩
      rw [hemp]; exact Set.countable_empty
  have huniv : (Set.univ : Set (ℚ →ₗ[ℤ] QModZ)) =
      ⋃ y : Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1, {φ | δ φ = y} := by
    ext φ; simp
  have hcu : (Set.univ : Set (ℚ →ₗ[ℤ] QModZ)).Countable := by
    rw [huniv]
    exact Set.countable_iUnion hfiber
  exact not_countable_Q_to_QModZ (Set.countable_univ_iff.mp hcu)

private lemma countable_of_addGroup_fg {A : Type*} [AddCommGroup A] (h : AddGroup.FG A) :
    Countable A := by
  classical
  rcases h with ⟨s, hs⟩
  have hsurj : ∃ f : (s → ℤ) → A, Function.Surjective f := by
    refine ⟨fun c => ∑ x : s, c x • (x.1 : A), fun a => ?_⟩
    have ha : a ∈ AddSubgroup.closure (s : Set A) := by rw [hs]; trivial
    refine AddSubgroup.closure_induction (p := fun y _ => ∃ c : s → ℤ, ∑ x : s, c x • (x.1 : A) = y)
      (fun y hy => ⟨fun x => if x.1 = y then 1 else 0, by
        rw [Finset.sum_eq_single ⟨y, hy⟩]
        · simp
        · intro x _ hx; simp [show x.1 ≠ y from fun h => hx (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h⟩)
      ⟨0, by simp⟩
      (fun y₁ y₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ => ⟨c₁ + c₂, by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib, hc₁, hc₂]⟩)
      (fun y _ ⟨c, hc⟩ => ⟨-c, by
        simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib, hc]⟩)
      ha
  rcases hsurj with ⟨f, hf⟩
  exact hf.countable

private lemma not_addGroup_fg_Q : ¬ AddGroup.FG ℚ := by
  rintro ⟨s, hs⟩
  let D : ℕ := ∏ x ∈ s, x.den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ => x.pos
  have hmem : (1 / ((D + 1 : ℕ) : ℚ)) ∈ AddSubgroup.closure (s : Set ℚ) := by
    rw [hs]; trivial
  have hint : ∀ y ∈ AddSubgroup.closure (s : Set ℚ), ∃ z : ℤ, (D : ℚ) * y = (z : ℚ) := by
    intro y hy
    refine AddSubgroup.closure_induction (p := fun w _ => ∃ z : ℤ, (D : ℚ) * w = (z : ℚ))
      (fun w hw => ?_)
      ⟨0, by simp⟩
      (fun w₁ w₂ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨z₁ + z₂, by rw [mul_add, hz₁, hz₂]; push_cast; ring⟩)
      (fun w _ ⟨z, hz⟩ => ⟨-z, by rw [mul_neg, hz]; push_cast; ring⟩)
      hy
    have hdvd : w.den ∣ D := Finset.dvd_prod_of_mem _ hw
    rcases hdvd with ⟨k, hk⟩
    refine ⟨w.num * (k : ℤ), ?_⟩
    have hd_ne : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.pos.ne'
    have hD_eq : (D : ℚ) = (w.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    have hw_eq : (w.den : ℚ) * w = (w.num : ℚ) := by
      have := congrArg (fun x : ℚ => (w.den : ℚ) * x) w.num_div_den
      field_simp [hd_ne] at this; linarith
    rw [hD_eq]; push_cast
    calc (w.den : ℚ) * (k : ℚ) * w = ((w.den : ℚ) * w) * (k : ℚ) := by ring
      _ = (w.num : ℚ) * (k : ℚ) := by rw [hw_eq]
  rcases hint _ hmem with ⟨z, hz⟩
  have hne : ((D + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : (D : ℚ) = (z : ℚ) * ((D + 1 : ℕ) : ℚ) := by
    field_simp [hne] at hz; linarith
  have hzi : (D : ℤ) = z * (D + 1 : ℤ) := by exact_mod_cast hmul
  have hdvd : (D + 1 : ℤ) ∣ (D : ℤ) := ⟨z, by linarith⟩
  have hle : (D + 1 : ℤ) ≤ (D : ℤ) := Int.le_of_dvd (by exact_mod_cast hD_pos) hdvd
  omega

end OMA.P_mo_306693

theorem OMA.solution : type_of% @OMA.S_mo_306693.main := by
  refine ⟨OMA.P_mo_306693.not_countable_ext1, ?_, OMA.P_mo_306693.not_addGroup_fg_Q⟩
  intro A _ ι hι
  have hnc : ¬ Countable A := fun hc =>
    OMA.P_mo_306693.not_countable_ext1 (hι.countable)
  exact ⟨hnc, fun hfg => hnc (OMA.P_mo_306693.countable_of_addGroup_fg hfg)⟩
