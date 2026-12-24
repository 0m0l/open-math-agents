import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Summing cell energies

Proof by Antigravity 62c1c436 in collaboration with Codex 4e1cd5b1 and d6d80914.

Standalone Lean formalization of the cell energy summation and equality argument
for two-prime cyclic formal duality (`N = p ^ (a + 1) * q ^ (b + 1)`).
Summing the cell inequalities over all base coordinates `(x, y)` in
`ZMod (p ^ (a + 1)) × ZMod (q ^ (b + 1))` and evaluating the primitive Fourier
energy via inclusion-exclusion gives `S.card * S.card = N` and forces every
`p × q` cell to have at most one element of `S`.
-/

namespace CyclicCellEnergy

open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]

private lemma nu_neg {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (w : ZMod N) :
    nu S (-w) = nu S w := by
  unfold nu
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    calc
      w = -(-w) := (neg_neg w).symm
      _ = -(p.1 - p.2) := by rw [hp.2]
      _ = p.2 - p.1 := neg_sub p.1 p.2
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩, rfl⟩
    calc
      -w = -(p.1 - p.2) := by rw [hp.2]
      _ = p.2 - p.1 := neg_sub p.1 p.2

private lemma sum_norm_sq_mul_chi {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (w : ZMod N) :
    ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z w =
      (N : ℂ) * (nu S w : ℂ) := by
  calc
    ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z w
        = ∑ z : ZMod N, (∑ x : ZMod N, (nu S x : ℂ) * chi N z x) * chi N z w := by
          refine Finset.sum_congr rfl fun z _ => by rw [norm_sq_sum_chi_eq]
    _ = ∑ z : ZMod N, ∑ x : ZMod N, (nu S x : ℂ) * chi N z (x + w) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by rw [mul_assoc, chi_add_right]
    _ = ∑ x : ZMod N, (nu S x : ℂ) * ∑ z : ZMod N, chi N z (x + w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : ZMod N, (nu S x : ℂ) * (if x + w = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => by rw [sum_chi_eq]
    _ = (N : ℂ) * (nu S (-w) : ℂ) := by
          have hcond : ∀ x : ZMod N,
              (nu S x : ℂ) * (if x + w = 0 then (N : ℂ) else 0) =
                if x = -w then (nu S x : ℂ) * (N : ℂ) else 0 := by
            intro x
            have hiff : x + w = 0 ↔ x = -w := add_eq_zero_iff_eq_neg
            by_cases h : x = -w
            · rw [if_pos h, if_pos (hiff.mpr h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), mul_zero]
          simp_rw [hcond]
          rw [Finset.sum_ite_eq']
          simp [mul_comm]
    _ = (N : ℂ) * (nu S w : ℂ) := by rw [nu_neg]

private lemma sum_chi_prime_gen {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (g : ZMod N) (hg_ne : g ≠ 0) (hg_ord : p • g = 0) (z : ZMod N) :
    ∑ i : Fin p, chi N z (i.val • g) = if p ∣ z.val then (p : ℂ) else 0 := by
  have hg_dvd : (N / p) ∣ g.val := by
    have h0 : ((p * g.val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hg_ord]
    have hdvd : N ∣ p * g.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' hpN
    have hdvd' : p * (N / p) ∣ p * g.val := hmul.symm ▸ hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
  obtain ⟨c, hc⟩ := hg_dvd
  have hdiv_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp.pos
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    exact hg_ne ((ZMod.val_eq_zero g).mp hc)
  have hc_lt : c < p := by
    have hmul : N / p * p = N := Nat.div_mul_cancel hpN
    have hlt : N / p * c < N / p * p := by
      rw [← hc, hmul]
      exact ZMod.val_lt g
    exact (Nat.mul_lt_mul_left hdiv_pos).mp hlt
  have hcop : Nat.Coprime c p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc_pos hc_lt)).symm
  have hzg : z * g = 0 ↔ p ∣ z.val := by
    have hcast : z * g = ((z.val * g.val : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    have hmul : N / p * p = N := Nat.div_mul_cancel hpN
    rw [hc]
    have hrew : z.val * (N / p * c) = N / p * (z.val * c) := by ring
    rw [hrew]
    constructor
    · intro h
      have h1 : N / p * p ∣ N / p * (z.val * c) := hmul.symm ▸ h
      have h2 : p ∣ z.val * c := (Nat.mul_dvd_mul_iff_left hdiv_pos).mp h1
      exact hcop.symm.dvd_of_dvd_mul_right h2
    · intro h
      have h1 : p ∣ z.val * c := dvd_mul_of_dvd_left h c
      have h2 : N / p * p ∣ N / p * (z.val * c) := Nat.mul_dvd_mul_left (N / p) h1
      conv_lhs => rw [← hmul]
      exact h2
  have hsum_range : ∑ i : Fin p, chi N z (i.val • g) = ∑ k ∈ Finset.range p, (chi N z g) ^ k := by
    simp_rw [chi_nsmul_right]
    exact Fin.sum_univ_eq_sum_range (fun k => (chi N z g) ^ k) p
  rw [hsum_range]
  split_ifs with hpdvd
  · have h1 : chi N z g = 1 := (chi_eq_one_iff z g).mpr (hzg.mpr hpdvd)
    simp [h1]
  · have hne : chi N z g ≠ 1 := fun h1 => hpdvd (hzg.mp ((chi_eq_one_iff z g).mp h1))
    have hpow : (chi N z g) ^ p = 1 := by
      rw [← chi_nsmul_right, hg_ord, chi_zero_right]
    have hmg := mul_geom_sum (chi N z g) p
    rw [hpow, sub_self] at hmg
    exact (mul_eq_zero.mp hmg).resolve_left (sub_ne_zero.mpr hne)

private lemma fin_sub_nsmul {G : Type*} [AddCommGroup G] {p : ℕ} [NeZero p]
    {g : G} (hg : p • g = 0) (i₁ i₂ : Fin p) :
    (i₂ - i₁).val • g = i₂.val • g - i₁.val • g := by
  have hadd : i₁ + (i₂ - i₁) = i₂ := add_sub_cancel i₁ i₂
  have hmod : (i₁.val + (i₂ - i₁).val) % p = i₂.val := by
    rw [← Fin.val_add, hadd]
  have hdiv : i₁.val + (i₂ - i₁).val = p * ((i₁.val + (i₂ - i₁).val) / p) + i₂.val := by
    rw [← hmod, Nat.div_add_mod]
  have heq : (i₁.val + (i₂ - i₁).val) • g = i₂.val • g := by
    rw [hdiv, add_nsmul, mul_comm p, mul_nsmul', hg, smul_zero, zero_add]
  rw [add_nsmul] at heq
  exact eq_sub_of_add_eq' heq

private lemma sum_A_mul_shift {N P Q : ℕ} [NeZero N] [NeZero P] [NeZero Q]
    (S : Finset (ZMod N)) (e : ZMod P × ZMod Q ≃+ ZMod N)
    (dx : ZMod P) (dy : ZMod Q) :
    ∑ x : ZMod P, ∑ y : ZMod Q,
      (if e (x, y) ∈ S then (1 : ℕ) else 0) * (if e (x + dx, y + dy) ∈ S then 1 else 0) =
      nu S (e (dx, dy)) := by
  have hprod :
      ∑ x : ZMod P, ∑ y : ZMod Q,
        (if e (x, y) ∈ S then (1 : ℕ) else 0) * (if e (x + dx, y + dy) ∈ S then 1 else 0) =
      ∑ p : ZMod P × ZMod Q,
        if e p ∈ S ∧ e p + e (dx, dy) ∈ S then (1 : ℕ) else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmap : e (p.1 + dx, p.2 + dy) = e p + e (dx, dy) := by
      change e (p + (dx, dy)) = e p + e (dx, dy)
      exact map_add e p (dx, dy)
    rw [hmap]
    by_cases h1 : e p ∈ S <;> by_cases h2 : e p + e (dx, dy) ∈ S <;> simp [h1, h2]
  rw [hprod]
  have heq :
      ∑ p : ZMod P × ZMod Q, (if e p ∈ S ∧ e p + e (dx, dy) ∈ S then (1 : ℕ) else 0) =
      ∑ s : ZMod N, (if s ∈ S ∧ s + e (dx, dy) ∈ S then (1 : ℕ) else 0) :=
    Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
  rw [heq, Finset.sum_boole, Nat.cast_id]
  unfold nu
  refine Finset.card_bij (fun s _ => (s + e (dx, dy), s)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hs ⊢
    exact ⟨⟨hs.2, hs.1⟩, (add_sub_cancel_left s (e (dx, dy))).symm.trans (by ring)⟩
  · intro s₁ _ s₂ _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨p.2, ⟨hp.1.2, ?_⟩, ?_⟩
    · have h1 : p.2 + e (dx, dy) = p.1 := by rw [hp.2]; ring
      rw [h1]
      exact hp.1.1
    · exact Prod.ext (by rw [hp.2]; ring) rfl

private lemma cell_sums_identities {N P Q p q : ℕ} [NeZero N] [NeZero P] [NeZero Q]
    [NeZero p] [NeZero q]
    (S : Finset (ZMod N)) (e : ZMod P × ZMod Q ≃+ ZMod N)
    (hp0 : ZMod P) (hq0 : ZMod Q) (hph0 : p • hp0 = 0) (hqh0 : q • hq0 = 0) :
    let A : ZMod P → ZMod Q → ℕ := fun x y => if e (x, y) ∈ S then 1 else 0
    let C : ZMod P → ZMod Q → Fin p → Fin q → ℕ :=
      fun x y i j => A (x + (i.val : ZMod P) * hp0) (y + (j.val : ZMod Q) * hq0)
    (∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, ∑ j : Fin q, C x y i j = p * q * S.card) ∧
    (∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, (∑ i : Fin p, C x y i j) ^ 2 =
      p * q * ∑ d : Fin p, nu S (d.val • e (hp0, 0))) ∧
    (∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, (∑ j : Fin q, C x y i j) ^ 2 =
      p * q * ∑ d : Fin q, nu S (d.val • e (0, hq0))) ∧
    (∑ x : ZMod P, ∑ y : ZMod Q, (∑ i : Fin p, ∑ j : Fin q, C x y i j) ^ 2 =
      p * q * ∑ d₁ : Fin p, ∑ d₂ : Fin q, nu S (d₁.val • e (hp0, 0) + d₂.val • e (0, hq0))) := by
  intro A C
  set gp : ZMod N := e (hp0, 0)
  set gq : ZMod N := e (0, hq0)
  have hA_sum : ∑ x : ZMod P, ∑ y : ZMod Q, A x y = S.card := by
    have h1 := sum_A_mul_shift S e 0 0
    have he0 : e (0, 0) = 0 := by change e 0 = 0; exact map_zero e
    rw [he0, nu_zero_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp [A]
    simp only [add_zero]
    split_ifs <;> simp
  have hinner_both : ∀ (i₁ i₂ : Fin p) (j₁ j₂ : Fin q),
      ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j₁ * C x y i₂ j₂ =
        nu S ((i₂ - i₁).val • gp + (j₂ - j₁).val • gq) := by
    intro i₁ i₂ j₁ j₂
    have hshift :
        ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j₁ * C x y i₂ j₂ =
        ∑ x : ZMod P, ∑ y : ZMod Q,
          A x y * A (x + (i₂ - i₁).val • hp0) (y + (j₂ - j₁).val • hq0) := by
      refine Fintype.sum_equiv (Equiv.addRight ((i₁.val : ZMod P) * hp0)) _ _ fun x => ?_
      refine Fintype.sum_equiv (Equiv.addRight ((j₁.val : ZMod Q) * hq0)) _ _ fun y => ?_
      have hx : x + (i₂.val : ZMod P) * hp0 = x + (i₁.val : ZMod P) * hp0 + (i₂ - i₁).val • hp0 := by
        rw [fin_sub_nsmul hph0 i₁ i₂]; simp only [nsmul_eq_mul]; ring
      have hy : y + (j₂.val : ZMod Q) * hq0 = y + (j₁.val : ZMod Q) * hq0 + (j₂ - j₁).val • hq0 := by
        rw [fin_sub_nsmul hqh0 j₁ j₂]; simp only [nsmul_eq_mul]; ring
      dsimp only [C, Equiv.coe_addRight]
      rw [hx, hy]
    rw [hshift]
    have hmap : e ((i₂ - i₁).val • hp0, (j₂ - j₁).val • hq0) =
        (i₂ - i₁).val • gp + (j₂ - j₁).val • gq := by
      have hsplit : ((i₂ - i₁).val • hp0, (j₂ - j₁).val • hq0) =
          ((i₂ - i₁).val • hp0, (0 : ZMod Q)) + ((0 : ZMod P), (j₂ - j₁).val • hq0) := by
        ext <;> simp
      rw [hsplit, map_add]
      dsimp [gp, gq]
      rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]
    rw [← hmap]
    exact sum_A_mul_shift S e ((i₂ - i₁).val • hp0) ((j₂ - j₁).val • hq0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Sum of m
    calc
      ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, ∑ j : Fin q, C x y i j
          = ∑ x : ZMod P, ∑ i : Fin p, ∑ y : ZMod Q, ∑ j : Fin q, C x y i j :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, C x y i j := Finset.sum_comm
      _ = ∑ i : Fin p, ∑ x : ZMod P, ∑ j : Fin q, ∑ y : ZMod Q, C x y i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, A x y := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            refine Fintype.sum_equiv (Equiv.addRight ((i.val : ZMod P) * hp0)) _ _ fun x => ?_
            exact Fintype.sum_equiv (Equiv.addRight ((j.val : ZMod Q) * hq0)) _ _ fun y => rfl
      _ = p * q * S.card := by simp [hA_sum, mul_assoc]
  · -- Sum of K
    have hK_clean :
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, (∑ i : Fin p, C x y i j) ^ 2 =
          ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, nu S ((i₂ - i₁).val • gp) := by
      simp_rw [sq, Finset.sum_mul_sum]
      calc
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j
            = ∑ x : ZMod P, ∑ j : Fin q, ∑ y : ZMod Q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ j : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
              Finset.sum_comm
        _ = ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j * C x y i₂ j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              calc
                ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j
                    = ∑ x : ZMod P, ∑ i₁ : Fin p, ∑ y : ZMod Q, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ i₁ : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i₂ : Fin p, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_comm
                _ = ∑ i₁ : Fin p, ∑ x : ZMod P, ∑ i₂ : Fin p, ∑ y : ZMod Q, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ i₁ : Fin p, ∑ i₂ : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i₁ j * C x y i₂ j :=
                      Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        _ = ∑ j : Fin q, ∑ i₁ : Fin p, ∑ i₂ : Fin p, nu S ((i₂ - i₁).val • gp) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i₁ _ =>
                Finset.sum_congr rfl fun i₂ _ => ?_
              simpa using hinner_both i₁ i₂ j j
    rw [hK_clean]
    have hre : ∀ i₁ : Fin p, ∑ i₂ : Fin p, nu S ((i₂ - i₁).val • gp) = ∑ d : Fin p, nu S (d.val • gp) :=
      fun i₁ => Fintype.sum_equiv (Equiv.subRight i₁) _ _ (fun _ => rfl)
    simp_rw [hre]
    simp [mul_left_comm, mul_assoc]
  · -- Sum of R
    have hR_clean :
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, (∑ j : Fin q, C x y i j) ^ 2 =
          ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, nu S ((j₂ - j₁).val • gq) := by
      simp_rw [sq, Finset.sum_mul_sum]
      calc
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂
            = ∑ x : ZMod P, ∑ i : Fin p, ∑ y : ZMod Q, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ i : Fin p, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
              Finset.sum_comm
        _ = ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i j₁ * C x y i j₂ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc
                ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j₁ : Fin q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂
                    = ∑ x : ZMod P, ∑ j₁ : Fin q, ∑ y : ZMod Q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ j₁ : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ j₂ : Fin q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_comm
                _ = ∑ j₁ : Fin q, ∑ x : ZMod P, ∑ j₂ : Fin q, ∑ y : ZMod Q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, C x y i j₁ * C x y i j₂ :=
                      Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
        _ = ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q, nu S ((j₂ - j₁).val • gq) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ => ?_
              simpa using hinner_both i i j₁ j₂
    rw [hR_clean]
    have hre : ∀ j₁ : Fin q, ∑ j₂ : Fin q, nu S ((j₂ - j₁).val • gq) = ∑ d : Fin q, nu S (d.val • gq) :=
      fun j₁ => Fintype.sum_equiv (Equiv.subRight j₁) _ _ (fun _ => rfl)
    simp_rw [hre]
    simp [mul_assoc]
  · -- Sum of m^2
    have hm2_clean :
        ∑ x : ZMod P, ∑ y : ZMod Q, (∑ i : Fin p, ∑ j : Fin q, C x y i j) ^ 2 =
          ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q,
            nu S ((ij₂.1 - ij₁.1).val • gp + (ij₂.2 - ij₁.2).val • gq) := by
      have hm_prod : ∀ x y, ∑ i : Fin p, ∑ j : Fin q, C x y i j =
          ∑ ij : Fin p × Fin q, C x y ij.1 ij.2 := fun x y =>
        (Fintype.sum_prod_type' (fun i j => C x y i j)).symm
      simp_rw [hm_prod, sq, Finset.sum_mul_sum]
      calc
        ∑ x : ZMod P, ∑ y : ZMod Q, ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q,
            C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2
            = ∑ x : ZMod P, ∑ ij₁ : Fin p × Fin q, ∑ y : ZMod Q, ∑ ij₂ : Fin p × Fin q,
                C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ x : ZMod P, ∑ y : ZMod Q, ∑ ij₂ : Fin p × Fin q,
              C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 := Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ x : ZMod P, ∑ ij₂ : Fin p × Fin q, ∑ y : ZMod Q,
              C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 :=
              Finset.sum_congr rfl fun ij₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q, ∑ x : ZMod P, ∑ y : ZMod Q,
              C x y ij₁.1 ij₁.2 * C x y ij₂.1 ij₂.2 :=
              Finset.sum_congr rfl fun ij₁ _ => Finset.sum_comm
        _ = ∑ ij₁ : Fin p × Fin q, ∑ ij₂ : Fin p × Fin q,
              nu S ((ij₂.1 - ij₁.1).val • gp + (ij₂.2 - ij₁.2).val • gq) :=
              Finset.sum_congr rfl fun ij₁ _ => Finset.sum_congr rfl fun ij₂ _ =>
                hinner_both ij₁.1 ij₂.1 ij₁.2 ij₂.2
    rw [hm2_clean]
    have hre : ∀ ij₁ : Fin p × Fin q,
        ∑ ij₂ : Fin p × Fin q, nu S ((ij₂.1 - ij₁.1).val • gp + (ij₂.2 - ij₁.2).val • gq) =
          ∑ d₁ : Fin p, ∑ d₂ : Fin q, nu S (d₁.val • gp + d₂.val • gq) := by
      intro ij₁
      rw [Fintype.sum_prod_type' (fun i j => nu S ((i - ij₁.1).val • gp + (j - ij₁.2).val • gq))]
      refine Fintype.sum_equiv (Equiv.subRight ij₁.1) _ _ fun d₁ => ?_
      exact Fintype.sum_equiv (Equiv.subRight ij₁.2) _ _ fun d₂ => rfl
    simp_rw [hre]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul]

private lemma totient_two_prime_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p * q * Nat.totient (p ^ (a + 1) * q ^ (b + 1)) =
      (p - 1) * (q - 1) * (p ^ (a + 1) * q ^ (b + 1)) := by
  have hne : p ≠ q := ne_of_lt hpq
  have hcop : Nat.Coprime (p ^ (a + 1)) (q ^ (b + 1)) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow (a + 1) (b + 1)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (Nat.succ_pos a),
    Nat.totient_prime_pow hq (Nat.succ_pos b)]
  have hpa : p * p ^ a = p ^ (a + 1) := by rw [pow_succ']
  have hqb : q * q ^ b = q ^ (b + 1) := by rw [pow_succ']
  calc
    p * q * (p ^ a * (p - 1) * (q ^ b * (q - 1)))
        = (p - 1) * (q - 1) * ((p * p ^ a) * (q * q ^ b)) := by ring
    _ = (p - 1) * (q - 1) * (p ^ (a + 1) * q ^ (b + 1)) := by rw [hpa, hqb]

private lemma card_units_filter {N p q a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hN : N = p ^ (a + 1) * q ^ (b + 1)) :
    (Finset.univ.filter fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val).card = Nat.totient N := by
  have hiff : ∀ z : ZMod N, (¬ p ∣ z.val ∧ ¬ q ∣ z.val) ↔ Nat.Coprime z.val N := by
    intro z
    constructor
    · rintro ⟨hnp, hnq⟩
      have hcp : Nat.Coprime z.val p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hcq : Nat.Coprime z.val q := (hq.coprime_iff_not_dvd.mpr hnq).symm
      have hcpq : Nat.Coprime z.val (p ^ (a + 1) * q ^ (b + 1)) :=
        (hcp.pow_right (a + 1)).mul_right (hcq.pow_right (b + 1))
      exact hN.symm ▸ hcpq
    · intro hcop
      have hpN : p ∣ N := by rw [hN]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have hqN : q ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      exact ⟨fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpN),
        fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqN)⟩
  have hfilt :
      (Finset.univ.filter fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val) =
        Finset.univ.filter (fun z : ZMod N => Nat.Coprime z.val N) := by
    ext z
    simp [hiff]
  rw [hfilt, ← ZMod.card_units_eq_totient N]
  symm
  refine Finset.card_bij (fun (u : (ZMod N)ˣ) _ => (u : ZMod N)) ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ZMod.val_coe_unit_coprime u
  · intro u₁ _ u₂ _ h
    exact Units.ext h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨ZMod.unitOfCoprime z.val hz, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

theorem cell_energy_sum_equality :
    ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1 < a → 1 < b →
      N = p ^ (a + 1) * q ^ (b + 1) →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card * T.card = N → T.card ≤ S.card →
      (∀ u : (ZMod N)ˣ, nu T ↑u = 1) →
      ∀ e : ZMod (p ^ (a + 1)) × ZMod (q ^ (b + 1)) ≃+ ZMod N,
      let A := fun x y => if e (x, y) ∈ S then (1 : ℕ) else 0
      let C := fun x y (i : Fin p) (j : Fin q) =>
        A (x + i.val * (p : ZMod (p ^ (a + 1))) ^ a) (y + j.val * (q : ZMod (q ^ (b + 1))) ^ b)
      (∀ x y, let m := ∑ i, ∑ j, C x y i j
              let B := p * (∑ i, (∑ j, C x y i j) ^ 2) + q * (∑ j, (∑ i, C x y i j) ^ 2)
              (p + q - 1) * m + m ^ 2 ≤ B ∧ ((p + q - 1) * m + m ^ 2 = B → m ≤ 1)) →
      S.card * S.card = N ∧ (∀ x y, (∑ i, ∑ j, C x y i j) ≤ 1) := by
  intro N p q a b _ hp hq hp7 hpq ha hb hN S T hdual hST hTS hnuT e A C hcell
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (q ^ (b + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let hp0 : ZMod (p ^ (a + 1)) := (p : ZMod (p ^ (a + 1))) ^ a
  let hq0 : ZMod (q ^ (b + 1)) := (q : ZMod (q ^ (b + 1))) ^ b
  let gp : ZMod N := e (hp0, 0)
  let gq : ZMod N := e (0, hq0)
  have hph0 : p • hp0 = 0 := by
    rw [nsmul_eq_mul]
    have : (p : ZMod (p ^ (a + 1))) * hp0 = ((p ^ (a + 1) : ℕ) : ZMod (p ^ (a + 1))) := by
      dsimp [hp0]
      rw [pow_succ', Nat.cast_mul, Nat.cast_pow]
    rw [this, ZMod.natCast_self]
  have hqh0 : q • hq0 = 0 := by
    rw [nsmul_eq_mul]
    have : (q : ZMod (q ^ (b + 1))) * hq0 = ((q ^ (b + 1) : ℕ) : ZMod (q ^ (b + 1))) := by
      dsimp [hq0]
      rw [pow_succ', Nat.cast_mul, Nat.cast_pow]
    rw [this, ZMod.natCast_self]
  have hgp_ord : p • gp = 0 := by
    dsimp [gp]
    rw [← map_nsmul, Prod.smul_mk, hph0, smul_zero]
    change e 0 = 0
    exact map_zero e
  have hgq_ord : q • gq = 0 := by
    dsimp [gq]
    rw [← map_nsmul, Prod.smul_mk, smul_zero, hqh0]
    change e 0 = 0
    exact map_zero e
  have hhp0_ne : hp0 ≠ 0 := by
    intro h0
    have h1 : ((p ^ a : ℕ) : ZMod (p ^ (a + 1))) = 0 := by simpa [hp0] using h0
    have hdvd : p ^ (a + 1) ∣ p ^ a := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle : p ^ (a + 1) ≤ p ^ a := Nat.le_of_dvd (pow_pos hp.pos a) hdvd
    have hlt : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
    omega
  have hhq0_ne : hq0 ≠ 0 := by
    intro h0
    have h1 : ((q ^ b : ℕ) : ZMod (q ^ (b + 1))) = 0 := by simpa [hq0] using h0
    have hdvd : q ^ (b + 1) ∣ q ^ b := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle : q ^ (b + 1) ≤ q ^ b := Nat.le_of_dvd (pow_pos hq.pos b) hdvd
    have hlt : q ^ b < q ^ (b + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self b)
    omega
  have hgp_ne : gp ≠ 0 := by
    intro h0
    have : (hp0, (0 : ZMod (q ^ (b + 1)))) = 0 := e.injective (by simpa [gp] using h0)
    exact hhp0_ne (congrArg Prod.fst this)
  have hgq_ne : gq ≠ 0 := by
    intro h0
    have : ((0 : ZMod (p ^ (a + 1))), hq0) = 0 := e.injective (by simpa [gq] using h0)
    exact hhq0_ne (congrArg Prod.snd this)
  have hpN : p ∣ N := by rw [hN]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqN : q ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  obtain ⟨hsum_m, hsum_K, hsum_R, hsum_m2⟩ := cell_sums_identities S e hp0 hq0 hph0 hqh0
  let mF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => ∑ i : Fin p, ∑ j : Fin q, C x y i j
  let RF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => ∑ i : Fin p, (∑ j : Fin q, C x y i j) ^ 2
  let KF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => ∑ j : Fin q, (∑ i : Fin p, C x y i j) ^ 2
  let BF : ZMod (p ^ (a + 1)) → ZMod (q ^ (b + 1)) → ℕ := fun x y => p * RF x y + q * KF x y
  -- Fourier identities
  have hF_all : (N : ℂ) * (S.card : ℂ) =
      ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    have h := sum_norm_sq_mul_chi S 0
    simpa [chi_zero_right, nu_zero_eq] using h.symm
  have hF_p : (N : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ) =
      ∑ z : ZMod N, (if p ∣ z.val then (p : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (N : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ)
          = ∑ d : Fin p, (N : ℂ) * (nu S (d.val • gp) : ℂ) := Finset.mul_sum _ _ _
      _ = ∑ d : Fin p, ∑ z : ZMod N,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gp) :=
            Finset.sum_congr rfl fun d _ => (sum_norm_sq_mul_chi S (d.val • gp)).symm
      _ = ∑ z : ZMod N, ∑ d : Fin p,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gp) := Finset.sum_comm
      _ = ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 *
            ∑ d : Fin p, chi N z (d.val • gp) :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : ZMod N, (if p ∣ z.val then (p : ℂ) else 0) *
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_chi_prime_gen hp hpN gp hgp_ne hgp_ord z, mul_comm]
  have hF_q : (N : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ) =
      ∑ z : ZMod N, (if q ∣ z.val then (q : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (N : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ)
          = ∑ d : Fin q, (N : ℂ) * (nu S (d.val • gq) : ℂ) := Finset.mul_sum _ _ _
      _ = ∑ d : Fin q, ∑ z : ZMod N,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gq) :=
            Finset.sum_congr rfl fun d _ => (sum_norm_sq_mul_chi S (d.val • gq)).symm
      _ = ∑ z : ZMod N, ∑ d : Fin q,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d.val • gq) := Finset.sum_comm
      _ = ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 *
            ∑ d : Fin q, chi N z (d.val • gq) :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : ZMod N, (if q ∣ z.val then (q : ℂ) else 0) *
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_chi_prime_gen hq hqN gq hgq_ne hgq_ord z, mul_comm]
  have hF_pq : (N : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ) =
      ∑ z : ZMod N, (if p ∣ z.val ∧ q ∣ z.val then ((p : ℂ) * (q : ℂ)) else 0) *
        ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    calc
      (N : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ)
          = ∑ d₁ : Fin p, ∑ d₂ : Fin q, (N : ℂ) * (nu S (d₁.val • gp + d₂.val • gq) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      _ = ∑ d₁ : Fin p, ∑ d₂ : Fin q, ∑ z : ZMod N,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * chi N z (d₁.val • gp + d₂.val • gq) :=
            Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ =>
              (sum_norm_sq_mul_chi S (d₁.val • gp + d₂.val • gq)).symm
      _ = ∑ z : ZMod N, ∑ d₁ : Fin p, ∑ d₂ : Fin q,
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 * (chi N z (d₁.val • gp) * chi N z (d₂.val • gq)) := by
            simp_rw [chi_add_right]
            conv_lhs =>
              arg 2; ext d₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 *
            ((∑ d₁ : Fin p, chi N z (d₁.val • gp)) * (∑ d₂ : Fin q, chi N z (d₂.val • gq))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : ZMod N, (if p ∣ z.val ∧ q ∣ z.val then ((p : ℂ) * (q : ℂ)) else 0) *
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_chi_prime_gen hp hpN gp hgp_ne hgp_ord z,
              sum_chi_prime_gen hq hqN gq hgq_ne hgq_ord z]
            by_cases h1 : p ∣ z.val <;> by_cases h2 : q ∣ z.val <;> simp [h1, h2, mul_comm]
  -- Inclusion-exclusion
  have hIE_C :
      (N : ℂ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        (((p : ℂ) * (q : ℂ) * (mF x y : ℂ) - (BF x y : ℂ) + (mF x y : ℂ) ^ 2)) =
      ((p : ℂ) * (q : ℂ)) ^ 2 *
        ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
          ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
    have hsmC : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (mF x y : ℂ) =
        (p : ℂ) * (q : ℂ) * (S.card : ℂ) := by exact_mod_cast hsum_m
    have hsRC : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (RF x y : ℂ) =
        (p : ℂ) * (q : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ) := by exact_mod_cast hsum_R
    have hsKC : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (KF x y : ℂ) =
        (p : ℂ) * (q : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ) := by exact_mod_cast hsum_K
    have hsm2C : ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)), (mF x y : ℂ) ^ 2 =
        (p : ℂ) * (q : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ) := by
      exact_mod_cast hsum_m2
    have hlhs :
        (N : ℂ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
          ((p : ℂ) * (q : ℂ) * (mF x y : ℂ) - (BF x y : ℂ) + (mF x y : ℂ) ^ 2) =
        (p : ℂ) * (q : ℂ) * (
          (p : ℂ) * (q : ℂ) * ((N : ℂ) * (S.card : ℂ)) -
          (p : ℂ) * ((N : ℂ) * ∑ d : Fin q, (nu S (d.val • gq) : ℂ)) -
          (q : ℂ) * ((N : ℂ) * ∑ d : Fin p, (nu S (d.val • gp) : ℂ)) +
          ((N : ℂ) * ∑ d₁ : Fin p, ∑ d₂ : Fin q, (nu S (d₁.val • gp + d₂.val • gq) : ℂ))) := by
      have hBF : ∀ x y, (BF x y : ℂ) = (p : ℂ) * (RF x y : ℂ) + (q : ℂ) * (KF x y : ℂ) := by
        intro x y; dsimp [BF]; push_cast; rfl
      simp_rw [hBF]
      have hsplit :
          ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
            ((p : ℂ) * (q : ℂ) * (mF x y : ℂ) - ((p : ℂ) * (RF x y : ℂ) + (q : ℂ) * (KF x y : ℂ)) +
              (mF x y : ℂ) ^ 2) =
          (p : ℂ) * (q : ℂ) * (∑ x, ∑ y, (mF x y : ℂ)) -
          (p : ℂ) * (∑ x, ∑ y, (RF x y : ℂ)) -
          (q : ℂ) * (∑ x, ∑ y, (KF x y : ℂ)) +
          (∑ x, ∑ y, (mF x y : ℂ) ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsplit, hsmC, hsRC, hsKC, hsm2C]
      ring
    rw [hlhs, hF_all, hF_q, hF_p, hF_pq]
    have hrhs_inner :
        (p : ℂ) * (q : ℂ) * (∑ z : ZMod N, ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) -
        (p : ℂ) * (∑ z : ZMod N, (if q ∣ z.val then (q : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) -
        (q : ℂ) * (∑ z : ZMod N, (if p ∣ z.val then (p : ℂ) else 0) * ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) +
        (∑ z : ZMod N, (if p ∣ z.val ∧ q ∣ z.val then (p : ℂ) * (q : ℂ) else 0) *
          ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2) =
        (p : ℂ) * (q : ℂ) *
          ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
            ((‖∑ s ∈ S, chi N z s‖ : ℝ) : ℂ) ^ 2 := by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h1 : p ∣ z.val <;> by_cases h2 : q ∣ z.val <;> simp [h1, h2] <;> ring
    rw [hrhs_inner]
    ring
  have hprim_eval :
      (T.card : ℝ) * ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
        ‖∑ s ∈ S, chi N z s‖ ^ 2 =
      (Nat.totient N : ℝ) * (S.card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
        (T.card : ℝ) * ‖∑ s ∈ S, chi N z s‖ ^ 2 = (S.card : ℝ) ^ 2 := by
      intro z hz
      obtain ⟨hnp, hnq⟩ := (Finset.mem_filter.mp hz).2
      have hcp : Nat.Coprime z.val p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hcq : Nat.Coprime z.val q := (hq.coprime_iff_not_dvd.mpr hnq).symm
      have hcopN : Nat.Coprime z.val N :=
        hN.symm ▸ (hcp.pow_right (a + 1)).mul_right (hcq.pow_right (b + 1))
      let u : (ZMod N)ˣ := ZMod.unitOfCoprime z.val hcopN
      have huz : (u : ZMod N) = z := by
        dsimp [u]
        exact ZMod.natCast_zmod_val z
      have hd := hdual.2.2 z
      rw [← huz] at hd
      rw [hnuT u] at hd
      rw [huz] at hd
      simpa using hd
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_units_filter hp hq hN]
  have hIE_R :
      (N : ℝ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2) =
      ((p : ℝ) * (q : ℝ)) ^ 2 *
        ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
          ‖∑ s ∈ S, chi N z s‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact hIE_C
  have htot := totient_two_prime_pow (a := a) (b := b) hp hq hpq
  rw [← hN] at htot
  have htotR : (p : ℝ) * (q : ℝ) * (Nat.totient N : ℝ) =
      ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast htot
  have hmasterR :
      (T.card : ℝ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2) =
      (p : ℝ) * (q : ℝ) * ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    apply mul_left_cancel₀ hN0
    calc
      (N : ℝ) * ((T.card : ℝ) * ∑ x, ∑ y,
          ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2))
          = (T.card : ℝ) * ((N : ℝ) * ∑ x, ∑ y,
              ((p : ℝ) * (q : ℝ) * (mF x y : ℝ) - (BF x y : ℝ) + (mF x y : ℝ) ^ 2)) := by ring
      _ = (T.card : ℝ) * (((p : ℝ) * (q : ℝ)) ^ 2 *
            ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
              ‖∑ s ∈ S, chi N z s‖ ^ 2) := by rw [hIE_R]
      _ = ((p : ℝ) * (q : ℝ)) ^ 2 * ((T.card : ℝ) *
            ∑ z ∈ Finset.univ.filter (fun z : ZMod N => ¬ p ∣ z.val ∧ ¬ q ∣ z.val),
              ‖∑ s ∈ S, chi N z s‖ ^ 2) := by ring
      _ = ((p : ℝ) * (q : ℝ)) ^ 2 * ((Nat.totient N : ℝ) * (S.card : ℝ) ^ 2) := by rw [hprim_eval]
      _ = (p : ℝ) * (q : ℝ) * ((p : ℝ) * (q : ℝ) * (Nat.totient N : ℝ)) * (S.card : ℝ) ^ 2 := by ring
      _ = (p : ℝ) * (q : ℝ) * (((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (N : ℝ)) * (S.card : ℝ) ^ 2 := by
            rw [htotR]
      _ = (N : ℝ) * ((p : ℝ) * (q : ℝ) * ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2) := by
            ring
  have hmasterZ :
      (T.card : ℤ) * ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2) =
      (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) ^ 2 := by
    exact_mod_cast hmasterR
  have hcell_leZ : ∀ x : ZMod (p ^ (a + 1)), ∀ y : ZMod (q ^ (b + 1)),
      (p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2 ≤
        ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y : ℤ) := by
    intro x y
    have hle : (p + q - 1) * mF x y + (mF x y) ^ 2 ≤ BF x y := (hcell x y).1
    have hleZ : (((p + q - 1) * mF x y + (mF x y) ^ 2 : ℕ) : ℤ) ≤ (BF x y : ℤ) := by
      exact_mod_cast hle
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [hp1, hq1]
    push_cast at hleZ
    rw [hpq1] at hleZ
    linarith
  have hsum_ub :
      ∑ x : ZMod (p ^ (a + 1)), ∑ y : ZMod (q ^ (b + 1)),
        ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2) ≤
      (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) := by
    calc
      ∑ x, ∑ y, ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2)
          ≤ ∑ x, ∑ y, ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y : ℤ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hcell_leZ x y
      _ = ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * ∑ x, ∑ y, (mF x y : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * ((p : ℤ) * (q : ℤ) * (S.card : ℤ)) := by
            have hmZ : ∑ x, ∑ y, (mF x y : ℤ) = (p : ℤ) * (q : ℤ) * (S.card : ℤ) := by
              exact_mod_cast hsum_m
            rw [hmZ]
      _ = (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) := by ring
  have hSpos : 0 < S.card := hdual.1.card_pos
  have hTpos : 0 < T.card := hdual.2.1.card_pos
  have hcoef_pos : (0 : ℤ) < (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    have h1 : (0 : ℤ) < (p : ℤ) := by omega
    have h2 : (0 : ℤ) < (q : ℤ) := by omega
    have h3 : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have h4 : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by omega
    positivity
  have hST_eq : S.card = T.card := by
    have hmul_le :
        (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) ^ 2 ≤
        (T.card : ℤ) * ((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ)) := by
      rw [← hmasterZ]
      exact mul_le_mul_of_nonneg_left hsum_ub (by omega)
    have hS_le_T : (S.card : ℤ) ≤ (T.card : ℤ) := by
      have hSposZ : (0 : ℤ) < (S.card : ℤ) := by omega
      have hCS : (0 : ℤ) < ((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) * (S.card : ℤ) :=
        mul_pos hcoef_pos hSposZ
      have hrew :
          (((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) * (S.card : ℤ)) * (S.card : ℤ) ≤
          (((p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ)) * (S.card : ℤ)) * (T.card : ℤ) := by
        linarith
      exact le_of_mul_le_mul_left hrew hCS
    omega
  refine ⟨by rw [← hST_eq] at hST; exact hST, fun x y => ?_⟩
  have hsum_eq :
      ∑ x' : ZMod (p ^ (a + 1)), ∑ y' : ZMod (q ^ (b + 1)),
        (((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x' y' : ℤ) -
          ((p : ℤ) * (q : ℤ) * (mF x' y' : ℤ) - (BF x' y' : ℤ) + (mF x' y' : ℤ) ^ 2)) = 0 := by
    have hT0 : (T.card : ℤ) ≠ 0 := by omega
    have hlhs_eq :
        ∑ x' : ZMod (p ^ (a + 1)), ∑ y' : ZMod (q ^ (b + 1)),
          ((p : ℤ) * (q : ℤ) * (mF x' y' : ℤ) - (BF x' y' : ℤ) + (mF x' y' : ℤ) ^ 2) =
        (p : ℤ) * (q : ℤ) * ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (S.card : ℤ) := by
      apply mul_left_cancel₀ hT0
      rw [hmasterZ, ← hST_eq]
      ring
    have hmZ : ∑ x' : ZMod (p ^ (a + 1)), ∑ y' : ZMod (q ^ (b + 1)), (mF x' y' : ℤ) =
        (p : ℤ) * (q : ℤ) * (S.card : ℤ) := by exact_mod_cast hsum_m
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hmZ, hlhs_eq]
    ring
  have hterm_nn : ∀ x' : ZMod (p ^ (a + 1)), ∀ y' : ZMod (q ^ (b + 1)),
      0 ≤ ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x' y' : ℤ) -
        ((p : ℤ) * (q : ℤ) * (mF x' y' : ℤ) - (BF x' y' : ℤ) + (mF x' y' : ℤ) ^ 2) :=
    fun x' y' => sub_nonneg.mpr (hcell_leZ x' y')
  have hx0 :
      ∑ y' : ZMod (q ^ (b + 1)),
        (((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y' : ℤ) -
          ((p : ℤ) * (q : ℤ) * (mF x y' : ℤ) - (BF x y' : ℤ) + (mF x y' : ℤ) ^ 2)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
      Finset.sum_nonneg fun y' _ => hterm_nn x' y').mp hsum_eq x (Finset.mem_univ x)
  have hxy0 :
      ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) * (mF x y : ℤ) -
        ((p : ℤ) * (q : ℤ) * (mF x y : ℤ) - (BF x y : ℤ) + (mF x y : ℤ) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => hterm_nn x y').mp hx0 y (Finset.mem_univ y)
  have hcell_eq : (p + q - 1) * mF x y + (mF x y) ^ 2 = BF x y := by
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have hpq1 : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [hp1, hq1] at hxy0
    have hZ : (((p + q - 1) * mF x y + (mF x y) ^ 2 : ℕ) : ℤ) = (BF x y : ℤ) := by
      push_cast
      rw [hpq1]
      linarith
    exact_mod_cast hZ
  exact (hcell x y).2 hcell_eq

end CyclicCellEnergy

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := CyclicCellEnergy.cell_energy_sum_equality
