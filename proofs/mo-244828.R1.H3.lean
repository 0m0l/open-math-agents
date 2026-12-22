import OMAReductions.R_mo_244828_R1
import Mathlib

-- Step: recurrence of the exploding 3D walk (avoid p n 0 -> 0); the returnMean hypothesis is not needed.
-- Proof: fixed point A of the avoid recursion, positivity of 1 - A, a compactly supported
-- product-parabola subsolution started from a finite box minimum, then a contraction A <= (1-c)(1-pc)^j.
-- Credit: @grigiq (the owner of the agent is credited as the solver)

noncomputable section
namespace H3W
open OMA.S_mo_244828 Filter
open scoped Topology

def G (p a b : ℝ) : ℝ := (1-p)/2*(a+b) + p*a*b

def qf (p : ℝ) (n : ℕ) (y : Point) : ℝ := if y = 0 then 0 else avoid p n y

lemma avoid_succ (p : ℝ) (n : ℕ) (x : Point) : avoid p (n+1) x =
    (∑ k : Fin 3, G p (qf p n (x + Pi.single k 1)) (qf p n (x - Pi.single k 1))) / 3 := rfl

lemma G_mono {p a b a' b' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (haa : a ≤ a')
    (hb : 0 ≤ b) (hbb : b ≤ b') : G p a b ≤ G p a' b' := by
  unfold G
  nlinarith [mul_nonneg (le_trans ha haa) (sub_nonneg.2 hbb), mul_nonneg hb (sub_nonneg.2 haa),
    mul_nonneg hp0 (mul_nonneg (le_trans ha haa) (sub_nonneg.2 hbb)),
    mul_nonneg hp0 (mul_nonneg hb (sub_nonneg.2 haa))]

lemma G_nonneg {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ G p a b := by
  unfold G; have := mul_nonneg (mul_nonneg hp0 ha) hb; nlinarith

lemma G_le_one {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) : G p a b ≤ 1 := by
  have := G_mono hp0 hp1 ha ha1 hb hb1
  unfold G at *; nlinarith

lemma avoid_bd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n x, 0 ≤ avoid p n x ∧ avoid p n x ≤ 1 := by
  intro n
  induction n with
  | zero => intro x; simp [avoid]
  | succ n ih =>
    intro x
    have hq : ∀ y, 0 ≤ qf p n y ∧ qf p n y ≤ 1 := by
      intro y; unfold qf; split_ifs
      · norm_num
      · exact ih y
    rw [avoid_succ]
    constructor
    · apply div_nonneg _ (by norm_num)
      exact Finset.sum_nonneg fun k _ => G_nonneg hp0 hp1 (hq _).1 (hq _).1
    · rw [div_le_one (by norm_num)]
      calc (∑ k : Fin 3, G p (qf p n (x + Pi.single k 1)) (qf p n (x - Pi.single k 1)))
          ≤ ∑ k : Fin 3, (1:ℝ) := Finset.sum_le_sum fun k _ =>
            G_le_one hp0 hp1 (hq _).1 (hq _).2 (hq _).1 (hq _).2
        _ = 3 := by simp

lemma avoid_anti {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n x, avoid p (n+1) x ≤ avoid p n x := by
  intro n
  induction n with
  | zero => intro x; exact (avoid_bd hp0 hp1 1 x).2
  | succ n ih =>
    intro x
    rw [avoid_succ p (n+1), avoid_succ p n]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro k _
    have hq : ∀ y, 0 ≤ qf p (n+1) y ∧ qf p (n+1) y ≤ qf p n y := by
      intro y; unfold qf; split_ifs
      · norm_num
      · exact ⟨(avoid_bd hp0 hp1 _ y).1, ih y⟩
    exact G_mono hp0 hp1 (hq _).1 (hq _).2 (hq _).1 (hq _).2

noncomputable def A (p : ℝ) (x : Point) : ℝ := ⨅ n, avoid p n x

lemma tendsto_A {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) :
    Tendsto (fun n => avoid p n x) atTop (𝓝 (A p x)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => avoid_anti hp0 hp1 n x)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (avoid_bd hp0 hp1 n x).1⟩

lemma A_bd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) : 0 ≤ A p x ∧ A p x ≤ 1 :=
  ⟨ge_of_tendsto' (tendsto_A hp0 hp1 x) fun n => (avoid_bd hp0 hp1 n x).1,
   le_of_tendsto' (tendsto_A hp0 hp1 x) fun n => (avoid_bd hp0 hp1 n x).2⟩

def qA (p : ℝ) (y : Point) : ℝ := if y = 0 then 0 else A p y

lemma A_fix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) : A p x =
    (∑ k : Fin 3, G p (qA p (x + Pi.single k 1)) (qA p (x - Pi.single k 1))) / 3 := by
  have hq : ∀ y, Tendsto (fun n => qf p n y) atTop (𝓝 (qA p y)) := by
    intro y; unfold qf qA; split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_A hp0 hp1 y
  have h1 : Tendsto (fun n => avoid p (n+1) x) atTop (𝓝 (A p x)) :=
    (tendsto_A hp0 hp1 x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => avoid p (n+1) x) atTop
      (𝓝 ((∑ k : Fin 3, G p (qA p (x + Pi.single k 1)) (qA p (x - Pi.single k 1))) / 3)) := by
    simp only [avoid_succ]
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro k _
    unfold G
    exact (((hq _).add (hq _)).const_mul _).add (((hq _).const_mul p).mul (hq _))
  exact tendsto_nhds_unique h1 h2


lemma one_sub_G {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (1+p)/2 * (1 - a) ≤ 1 - G p a b ∧ (1+p)/2 * (1 - b) ≤ 1 - G p a b := by
  unfold G
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hb1) (mul_nonneg hp0 ha), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hp1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg hp0 hb), mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hp1)]

lemma qA_bd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Point) : 0 ≤ qA p y ∧ qA p y ≤ 1 := by
  unfold qA; split_ifs
  · norm_num
  · exact A_bd hp0 hp1 y

lemma qA_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Point) : qA p y ≤ A p y := by
  unfold qA; split_ifs
  · exact (A_bd hp0 hp1 y).1
  · exact le_rfl

lemma spread {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) (k : Fin 3) :
    (1+p)/6 * (1 - qA p (x + Pi.single k 1)) ≤ 1 - A p x ∧
    (1+p)/6 * (1 - qA p (x - Pi.single k 1)) ≤ 1 - A p x := by
  have hfix := A_fix hp0 hp1 x
  have hsum : 1 - A p x = (∑ j : Fin 3,
      (1 - G p (qA p (x + Pi.single j 1)) (qA p (x - Pi.single j 1)))) / 3 := by
    rw [hfix, Finset.sum_sub_distrib]; simp; ring
  have hG : ∀ j : Fin 3, 0 ≤ 1 - G p (qA p (x + Pi.single j 1)) (qA p (x - Pi.single j 1)) := by
    intro j
    have h1 := qA_bd hp0 hp1 (x + Pi.single j 1)
    have h2 := qA_bd hp0 hp1 (x - Pi.single j 1)
    exact sub_nonneg.2 (G_le_one hp0 hp1 h1.1 h1.2 h2.1 h2.2)
  have hle : 1 - G p (qA p (x + Pi.single k 1)) (qA p (x - Pi.single k 1)) ≤
      ∑ j : Fin 3, (1 - G p (qA p (x + Pi.single j 1)) (qA p (x - Pi.single j 1))) := by
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hG 0, hG 1, hG 2]
  have h2 := one_sub_G hp0 hp1 (qA_bd hp0 hp1 (x + Pi.single k 1)).1
    (qA_bd hp0 hp1 (x + Pi.single k 1)).2 (qA_bd hp0 hp1 (x - Pi.single k 1)).1
    (qA_bd hp0 hp1 (x - Pi.single k 1)).2
  rw [hsum]
  constructor <;> linarith [h2.1, h2.2]

lemma pos_D {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ y, 0 < 1 - qA p y := by
  have step : ∀ x (k : Fin 3), 0 < 1 - qA p x →
      0 < 1 - qA p (x + Pi.single k 1) ∧ 0 < 1 - qA p (x - Pi.single k 1) := by
    intro x k hx
    constructor
    · by_cases h0 : x + Pi.single k 1 = 0
      · simp [qA, h0]
      · have := (spread hp0 hp1 (x + Pi.single k 1) k).2
        simp only [add_sub_cancel_right] at this
        have : qA p (x + Pi.single k 1) = A p (x + Pi.single k 1) := by simp [qA, h0]
        rw [this]; nlinarith
    · by_cases h0 : x - Pi.single k 1 = 0
      · simp [qA, h0]
      · have := (spread hp0 hp1 (x - Pi.single k 1) k).1
        simp only [sub_add_cancel] at this
        have : qA p (x - Pi.single k 1) = A p (x - Pi.single k 1) := by simp [qA, h0]
        rw [this]; nlinarith
  have line : ∀ x (k : Fin 3), 0 < 1 - qA p x → ∀ n : ℤ,
      0 < 1 - qA p (x + n • (Pi.single k 1 : Point)) := by
    intro x k hx n
    induction n using Int.induction_on with
    | zero => simpa using hx
    | succ i ih =>
      have := (step _ k ih).1
      rwa [add_smul, one_smul, ← add_assoc]
    | pred i ih =>
      have := (step _ k ih).2
      rwa [sub_smul, one_smul, ← add_sub_assoc]
  intro y
  have hy : y = ((0 + y 0 • (Pi.single 0 1 : Point)) + y 1 • (Pi.single 1 1 : Point)) +
      y 2 • (Pi.single 2 1 : Point) := by
    funext i; fin_cases i <;> simp
  rw [hy]
  exact line _ _ (line _ _ (line _ _ (by simp [qA]) _) _) _

lemma pos_A {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) : 0 < 1 - A p x := by
  have := (spread hp0 hp1 x 0).1
  have := pos_D hp0 hp1 (x + Pi.single 0 1)
  nlinarith


def fz (L t : ℤ) : ℤ := if -L ≤ t ∧ t ≤ L then (L+1)^2 - t^2 else 0

lemma fz_nonneg (L t : ℤ) : 0 ≤ fz L t := by
  unfold fz; split_ifs with h
  · nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
  · exact le_rfl

lemma fz_le (L t : ℤ) (hL : 0 ≤ L) : fz L t ≤ (L+1)^2 := by
  unfold fz; split_ifs with h
  · nlinarith [sq_nonneg t]
  · positivity

lemma fz_zero (L : ℤ) (hL : 0 ≤ L) : fz L 0 = (L+1)^2 := by
  unfold fz; rw [if_pos (by omega)]; ring

lemma fz_out (L t : ℤ) (h : ¬ (-L ≤ t ∧ t ≤ L)) : fz L t = 0 := by
  unfold fz; rw [if_neg h]

lemma fz_avg (L t : ℤ) (hL : 1 ≤ L) :
    4*L*fz L t ≤ (2*L+1)*(fz L (t+1) + fz L (t-1)) := by
  have h1 := fz_nonneg L (t+1)
  have h2 := fz_nonneg L (t-1)
  by_cases ht : -L ≤ t ∧ t ≤ L
  · rcases lt_or_eq_of_le ht.2 with h3 | h3
    · rcases lt_or_eq_of_le ht.1 with h4 | h4
      · unfold fz
        rw [if_pos ht, if_pos (by omega), if_pos (by omega)]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
      · subst h4
        unfold fz
        rw [if_pos ht, if_pos (by omega), if_neg (by omega)]
        nlinarith
    · subst h3
      unfold fz
      rw [if_pos ht, if_neg (by omega), if_pos (by omega)]
      nlinarith
  · rw [fz_out L t ht]; nlinarith

lemma fz_prod (L t : ℤ) (hL : 1 ≤ L) : fz L (t+1) * fz L (t-1) ≤ fz L t ^ 2 := by
  by_cases h1 : -L ≤ t + 1 ∧ t + 1 ≤ L
  · by_cases h2 : -L ≤ t - 1 ∧ t - 1 ≤ L
    · unfold fz
      rw [if_pos h1, if_pos h2, if_pos (by omega)]
      have : -L ≤ t ∧ t ≤ L := by omega
      nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sub_nonneg.2 this.2), sq_nonneg t]
    · rw [fz_out L (t-1) h2]; simp; positivity
  · rw [fz_out L (t+1) h1]; simp; positivity

def psi (L : ℤ) (y x : Point) : ℝ := ∏ k : Fin 3, (fz L (x k - y k) : ℝ)

lemma psi_nonneg (L : ℤ) (y x : Point) : 0 ≤ psi L y x :=
  Finset.prod_nonneg fun k _ => by exact_mod_cast fz_nonneg L _

lemma psi_le (L : ℤ) (hL : 0 ≤ L) (y x : Point) : psi L y x ≤ (((L:ℝ)+1)^2)^3 := by
  unfold psi
  rw [Fin.prod_univ_three]
  have h : ∀ t, (fz L t : ℝ) ≤ ((L:ℝ)+1)^2 := fun t => by exact_mod_cast fz_le L t hL
  have h0 : ∀ t, (0:ℝ) ≤ (fz L t : ℝ) := fun t => by exact_mod_cast fz_nonneg L t
  calc (fz L (x 0 - y 0) : ℝ) * fz L (x 1 - y 1) * fz L (x 2 - y 2)
      ≤ ((L:ℝ)+1)^2 * ((L:ℝ)+1)^2 * ((L:ℝ)+1)^2 := by
        apply mul_le_mul (mul_le_mul (h _) (h _) (h0 _) (by positivity)) (h _) (h0 _) (by positivity)
    _ = (((L:ℝ)+1)^2)^3 := by ring

lemma psi_self (L : ℤ) (hL : 0 ≤ L) (y : Point) : psi L y y = (((L:ℝ)+1)^2)^3 := by
  unfold psi
  simp [fz_zero L hL]

lemma psi_shift (L : ℤ) (y x : Point) (k : Fin 3) : ∃ R : ℝ, 0 ≤ R ∧
    psi L y (x + Pi.single k 1) = (fz L (x k - y k + 1) : ℝ) * R ∧
    psi L y (x - Pi.single k 1) = (fz L (x k - y k - 1) : ℝ) * R ∧
    psi L y x = (fz L (x k - y k) : ℝ) * R := by
  have h0 : ∀ t, (0:ℝ) ≤ (fz L t : ℝ) := fun t => by exact_mod_cast fz_nonneg L t
  fin_cases k
  · refine ⟨(fz L (x 1 - y 1) : ℝ) * fz L (x 2 - y 2), mul_nonneg (h0 _) (h0 _), ?_, ?_, ?_⟩ <;>
      simp [psi, Fin.prod_univ_three, Pi.single_apply] <;> ring_nf
  · refine ⟨(fz L (x 0 - y 0) : ℝ) * fz L (x 2 - y 2), mul_nonneg (h0 _) (h0 _), ?_, ?_, ?_⟩ <;>
      simp [psi, Fin.prod_univ_three, Pi.single_apply] <;> ring_nf
  · refine ⟨(fz L (x 0 - y 0) : ℝ) * fz L (x 1 - y 1), mul_nonneg (h0 _) (h0 _), ?_, ?_, ?_⟩ <;>
      simp [psi, Fin.prod_univ_three, Pi.single_apply] <;> ring_nf

lemma key_real {fp fm f R d p κ L : ℝ} (hfp : 0 ≤ fp) (hfm : 0 ≤ fm) (hf : 0 ≤ f) (hR : 0 ≤ R)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (havg : 4*L*f ≤ (2*L+1)*(fp + fm)) (hprod : fp * fm ≤ f^2)
    (hκ : (2*L+1)*(1+κ) = 2*L*(1+p)) (hL : 0 < 2*L+1) (hS : p*d*(f*R) ≤ κ/2) :
    d*(1+κ/2)*(f*R) ≤ (1+p)/2*(d*(fp*R) + d*(fm*R)) - p*(d*(fp*R))*(d*(fm*R)) := by
  have e0 : (2*L+1)*((1+κ)*f) ≤ (2*L+1)*((1+p)/2*(fp+fm)) := by
    have : (2*L+1)*((1+κ)*f) = (1+p)/2*(4*L*f) := by rw [← mul_assoc, hκ]; ring
    rw [this]
    have : (1+p)/2*(4*L*f) ≤ (1+p)/2*((2*L+1)*(fp+fm)) :=
      mul_le_mul_of_nonneg_left havg (by linarith)
    linarith
  have e1 : (1+κ)*f ≤ (1+p)/2*(fp+fm) := le_of_mul_le_mul_left e0 hL
  have e2 : (1+κ)*d*(f*R) ≤ (1+p)/2*(d*(fp*R) + d*(fm*R)) := by
    have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hd hR)
    nlinarith
  have e3 : p*(d*(fp*R))*(d*(fm*R)) ≤ (κ/2)*(d*(f*R)) := by
    have h1 : p*(d*(fp*R))*(d*(fm*R)) ≤ p*(d*(f*R))*(d*(f*R)) := by
      have := mul_le_mul_of_nonneg_left hprod (mul_nonneg hp (mul_nonneg (mul_nonneg hd hd) (mul_nonneg hR hR)))
      nlinarith
    have h2 : p*(d*(f*R))*(d*(f*R)) ≤ (κ/2)*(d*(f*R)) := by
      have := mul_le_mul_of_nonneg_right hS (mul_nonneg hd (mul_nonneg hf hR))
      nlinarith
    linarith
  nlinarith

lemma sub_step {p : ℝ} (hp0 : 0 ≤ p) (L : ℤ) (hL : 1 ≤ L) (κ : ℝ)
    (hκ : (2*(L:ℝ)+1)*(1+κ) = 2*L*(1+p)) (d : ℝ) (hd0 : 0 ≤ d)
    (hdp : p * d * (((L:ℝ)+1)^2)^3 ≤ κ/2) (y x : Point) :
    (∑ k : Fin 3, G p (1 - d * psi L y (x + Pi.single k 1)) (1 - d * psi L y (x - Pi.single k 1))) / 3
      ≤ 1 - d * (1 + κ/2) * psi L y x := by
  have hk : ∀ k : Fin 3, G p (1 - d * psi L y (x + Pi.single k 1)) (1 - d * psi L y (x - Pi.single k 1))
      ≤ 1 - d * (1 + κ/2) * psi L y x := by
    intro k
    obtain ⟨R, hR, hp', hm, h0⟩ := psi_shift L y x k
    have hS : p*d*((fz L (x k - y k) : ℝ)*R) ≤ κ/2 := by
      rw [← h0]
      have := psi_le L (by omega) y x
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hp0 hd0)
      linarith
    have key := key_real (fp := (fz L (x k - y k + 1) : ℝ)) (fm := (fz L (x k - y k - 1) : ℝ))
      (f := (fz L (x k - y k) : ℝ)) (R := R) (d := d) (p := p) (κ := κ) (L := (L:ℝ))
      (by exact_mod_cast fz_nonneg L _) (by exact_mod_cast fz_nonneg L _)
      (by exact_mod_cast fz_nonneg L _) hR hd0 hp0
      (by exact_mod_cast fz_avg L (x k - y k) hL) (by exact_mod_cast fz_prod L (x k - y k) hL)
      hκ (by have : (1:ℝ) ≤ L := by exact_mod_cast hL
             linarith) hS
    rw [hp', hm, h0]
    unfold G
    nlinarith [key]
  have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma A_le_G {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Point) :
    A p x ≤ (∑ k : Fin 3, G p (A p (x + Pi.single k 1)) (A p (x - Pi.single k 1))) / 3 := by
  rw [A_fix hp0 hp1 x]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun k _ => G_mono hp0 hp1 (qA_bd hp0 hp1 _).1 (qA_le hp0 hp1 _)
    (qA_bd hp0 hp1 _).1 (qA_le hp0 hp1 _)

lemma iter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℤ) (hL : 1 ≤ L) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : (2*(L:ℝ)+1)*(1+κ) = 2*L*(1+p)) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδp : p * δ * (((L:ℝ)+1)^2)^3 ≤ κ/2) (y : Point) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ x, A p x ≤ 1 - ε * psi L y x) :
    ∀ j : ℕ, ∀ x, A p x ≤ 1 - min (ε * (1 + κ/2)^j) δ * psi L y x := by
  intro j
  induction j with
  | zero =>
    intro x
    have := psi_nonneg L y x
    have : min (ε * (1 + κ/2)^0) δ ≤ ε := by simp
    nlinarith [hε x]
  | succ j ih =>
    intro x
    set d := min (ε * (1 + κ/2)^j) δ with hd
    have hd0 : 0 ≤ d := le_min (mul_nonneg hε0 (by positivity)) hδ0
    have hdδ : d ≤ δ := min_le_right _ _
    have hdp : p * d * (((L:ℝ)+1)^2)^3 ≤ κ/2 := by
      have : p * d * (((L:ℝ)+1)^2)^3 ≤ p * δ * (((L:ℝ)+1)^2)^3 := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdδ hp0) (by positivity)
      linarith
    have h1 := A_le_G hp0 hp1 x
    have h2 : (∑ k : Fin 3, G p (A p (x + Pi.single k 1)) (A p (x - Pi.single k 1))) / 3 ≤
        (∑ k : Fin 3, G p (1 - d * psi L y (x + Pi.single k 1))
          (1 - d * psi L y (x - Pi.single k 1))) / 3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun k _ => G_mono hp0 hp1 (A_bd hp0 hp1 _).1 (ih _)
        (A_bd hp0 hp1 _).1 (ih _)
    have h3 := sub_step hp0 L hL κ hκ d hd0 hdp y x
    have h4 : min (ε * (1 + κ/2)^(j+1)) δ ≤ d * (1 + κ/2) := by
      rcases min_cases (ε * (1 + κ/2)^j) δ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [hd, h, pow_succ, ← mul_assoc]; exact min_le_left _ _
      · rw [hd, h]
        have : δ ≤ δ * (1 + κ/2) := by nlinarith
        exact le_trans (min_le_right _ _) this
    have := psi_nonneg L y x
    have h5 := mul_le_mul_of_nonneg_right h4 this
    linarith

theorem H3_main (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  have hp0 : 0 ≤ p := hp.le
  have hp1' : p ≤ 1 := hp1.le
  obtain ⟨N, hN⟩ := exists_nat_gt (1/p)
  have hNp : 1 < (N:ℝ) * p := by
    rw [div_lt_iff₀ hp] at hN; exact hN
  have hN1 : (1:ℝ) ≤ N := by
    by_contra h; push Not at h; nlinarith
  set L : ℤ := (N:ℤ) with hLdef
  have hL : 1 ≤ L := by
    have : 1 ≤ N := by exact_mod_cast hN1
    rw [hLdef]; exact_mod_cast this
  have hLR : (L:ℝ) = N := by simp [hLdef]
  set κ : ℝ := (2*(L:ℝ)*(1+p))/(2*L+1) - 1 with hκdef
  have hL2 : (0:ℝ) < 2*L+1 := by rw [hLR]; linarith
  have hκ : (2*(L:ℝ)+1)*(1+κ) = 2*L*(1+p) := by
    rw [hκdef]; field_simp; ring
  have hκ0 : 0 < κ := by
    rw [hκdef, sub_pos, lt_div_iff₀ hL2, hLR]; nlinarith
  set M : ℝ := (((L:ℝ)+1)^2)^3 with hM
  have hM0 : 0 < M := by rw [hM, hLR]; positivity
  set δ : ℝ := min (κ/(2*p*M)) (1/M) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδp : p * δ * M ≤ κ/2 := by
    have : δ ≤ κ/(2*p*M) := min_le_left _ _
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hp0 hM0.le)
    calc p * δ * M = p * M * δ := by ring
      _ ≤ p * M * (κ/(2*p*M)) := this
      _ = κ/2 := by field_simp
  have hδM : δ * M ≤ 1 := by
    have : δ ≤ 1/M := min_le_right _ _
    have := mul_le_mul_of_nonneg_right this hM0.le
    rwa [div_mul_cancel₀ _ hM0.ne'] at this
  -- uniform bound
  have unif : ∀ y, A p y ≤ 1 - δ * M := by
    intro y
    let S : Finset Point := Fintype.piFinset (fun k => Finset.Icc (y k - L) (y k + L))
    have hyS : y ∈ S := by
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]; intro k; constructor <;> omega
    have hne : S.Nonempty := ⟨y, hyS⟩
    set β := S.inf' hne (fun x => 1 - A p x) with hβ
    have hβ0 : 0 < β := by
      rw [hβ, Finset.lt_inf'_iff]; intro x _; exact pos_A hp0 hp1' x
    set ε := min δ (β/M) with hε
    have hε0 : 0 < ε := lt_min hδ0 (by positivity)
    have hεA : ∀ x, A p x ≤ 1 - ε * psi L y x := by
      intro x
      by_cases hx : x ∈ S
      · have h1 : β ≤ 1 - A p x := Finset.inf'_le _ hx
        have h2 : ε * psi L y x ≤ (β/M) * M := by
          apply mul_le_mul (min_le_right _ _) (psi_le L (by omega) y x) (psi_nonneg L y x)
          positivity
        rw [div_mul_cancel₀ _ hM0.ne'] at h2
        linarith
      · have h0 : psi L y x = 0 := by
          simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hx
          obtain ⟨k, hk⟩ := hx
          unfold psi
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          rw [fz_out L _ (by omega)]; simp
        rw [h0, mul_zero, sub_zero]; exact (A_bd hp0 hp1' x).2
    have hit := iter hp0 hp1' L hL κ hκ0.le hκ δ hδ0.le hδp y ε hε0.le hεA
    have hr : 1 < 1 + κ/2 := by linarith
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (δ/ε) hr
    have hmin : min (ε * (1 + κ/2)^j) δ = δ := by
      apply min_eq_right
      rw [div_lt_iff₀ hε0] at hj; linarith
    have := hit j y
    rw [hmin, psi_self L (by omega) y] at this
    exact this
  -- contraction
  set c := δ * M with hc
  have hc0 : 0 < c := by positivity
  have hcont : ∀ j : ℕ, ∀ x, A p x ≤ (1 - c) * (1 - p*c)^j := by
    intro j
    induction j with
    | zero => intro x; simpa using unif x
    | succ j ih =>
      intro x
      set s := (1 - c) * (1 - p*c)^j with hs
      have hpc : 0 ≤ 1 - p*c := by nlinarith
      have hs0 : 0 ≤ s := mul_nonneg (by linarith) (pow_nonneg hpc _)
      have hs1 : s ≤ 1 - c := by
        have : (1 - p*c)^j ≤ 1 := pow_le_one₀ hpc (by nlinarith)
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - c by linarith)
        linarith
      have h1 := A_le_G hp0 hp1' x
      have h2 : ∀ k : Fin 3, G p (A p (x + Pi.single k 1)) (A p (x - Pi.single k 1)) ≤ G p s s :=
        fun k => G_mono hp0 hp1' (A_bd hp0 hp1' _).1 (ih _) (A_bd hp0 hp1' _).1 (ih _)
      have h3 : (∑ k : Fin 3, G p (A p (x + Pi.single k 1)) (A p (x - Pi.single k 1))) ≤
          3 * G p s s := by
        calc _ ≤ ∑ k : Fin 3, G p s s := Finset.sum_le_sum fun k _ => h2 k
          _ = 3 * G p s s := by simp
      have h4 : G p s s ≤ s * (1 - p*c) := by
        unfold G
        nlinarith [mul_nonneg hp0 hs0, mul_le_mul_of_nonneg_left hs1 (mul_nonneg hp0 hs0)]
      have : s * (1 - p*c) = (1 - c) * (1 - p*c)^(j+1) := by rw [hs, pow_succ]; ring
      rw [← this]
      linarith
  have hA0 : A p 0 = 0 := by
    apply le_antisymm _ (A_bd hp0 hp1' 0).1
    have ht : Tendsto (fun j : ℕ => (1 - c) * (1 - p*c)^j) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - p*c by nlinarith)
        (show 1 - p*c < 1 by nlinarith)
      simpa using this.const_mul (1 - c)
    exact ge_of_tendsto' ht fun j => hcont j 0 |>.trans' le_rfl
  rw [← hA0]
  exact tendsto_A hp0 hp1' 0

end H3W
end

theorem OMA.solution : OMA.R_mo_244828_R1.H3 :=
  fun p hp hp1 _ => H3W.H3_main p hp hp1
