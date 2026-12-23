import OMAReductions.R_erdos_1156_R3_H4_R1

namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
def cutoff : ℕ := (fun m : ℕ => 2 ^ m)^[5] 10000
def err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
def L (n : ℕ) : ℝ := Real.log n / Real.log 2
def g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
def Win (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
def Base (n k : ℕ) : Prop := Win n (k+1)
variable {n : ℕ}
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  num s P / s.card
def av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
  (∑ a ∈ s, Z a) / s.card
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
def eps (n : ℕ) := err n / 100
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Block n)
abbrev Item (n : ℕ) := Fam n × Fam n
def indep (G : Graph n) (U : Block n) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
def proper (G : Graph n) (P : Fam n) := ∀ U ∈ P, indep G U
def family (a : ℕ) (G : Graph n) : Fam n :=
  Finset.univ.filter fun U => U.card = a ∧ indep G U
def Y (a : ℕ) (G : Graph n) : ℝ := (family a G).card
def unionV (P : Fam n) : Block n := P.biUnion id
def leftV (P : Fam n) : Block n := Finset.univ \ unionV P
def disj (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
def d (a : ℕ) : ℝ := Nat.choose a 2
def nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
def pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
def allG (n : ℕ) : Finset (Graph n) := Finset.univ
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Dense (n b : ℕ) (y : ℝ) : Prop :=
  |(b : ℝ) - g n| ≤ 5 ∧ nu n b = powN n (1+y) ∧ -1/100 ≤ y ∧ y ≤ 51/100
def bins (S : Block n) (k a : ℕ) : Finset (Fam n) :=
  Finset.univ.filter fun P =>
    disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
def wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
def Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
def distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
def Saddle (M K c : ℕ) (z : ℝ) : Prop :=
  0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
def zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
def S (M K c : ℕ) : ℝ :=
  let z := zeta M K c
  M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
abbrev Profile := ℕ → ℕ
def shapes (R : Block n) (K c : ℕ) (r : Profile) : Finset (Fam n) :=
  (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
    (P.filter fun U => U.card = i).card = r i
def edgesIn (c : ℕ) (r : Profile) : ℝ :=
  ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
def multiplicity (M c : ℕ) (r : Profile) : ℝ :=
  M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
def Rounded (n M K c : ℕ) (r : Profile) : Prop :=
  (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
  (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
  (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
    r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
  (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
def Params (n M K c : ℕ) : Prop :=
  85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
  |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
def SubGaussian (M K c : ℕ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
    Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
def ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
  Rounded n M K c r ∧
  |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
def Catalog (n : ℕ) : Prop :=
  ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
    SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
structure Trial (n : ℕ) where
  C : Finset (Item n)
  term : Item n → Graph n → ℝ
  raw : Item n → ℝ
  norm : ℝ
  near : Item n → Item n → Prop
  farCost : Item n → Item n → ℝ
  nearCost : Item n → Item n → ℝ
  loss : ℝ
  cap : ℝ
def Trial.Z (T : Trial n) (G : Graph n) := ∑ i ∈ T.C, T.term i G
def Trial.ScaleOK (T : Trial n) : Prop :=
  0 < T.norm ∧ 0 ≤ T.loss ∧ 0 ≤ T.cap ∧ T.loss * T.cap ≤ eps n * T.norm ∧
  (∀ i ∈ T.C, 0 ≤ T.raw i) ∧ (1-eps n)*T.norm ≤ ∑ i ∈ T.C, T.raw i ∧
  (∑ i ∈ T.C, T.raw i) ≤ T.norm
section Avoidance
variable {ι : Type} [Fintype ι]
def allOn (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
def probBits (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
  ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
def avoids {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
  ∀ j, ¬ E j ⊆ R
def BitLoss : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (U : Finset α)
    (D : Finset (Fin m)), (∀ i ∈ D, ¬ Disjoint (E i) U) →
    let C := probBits p (avoids E)
    let change := allOn p U - probBits p (fun R => U ⊆ R ∧ avoids E R) / C
    let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
    let q := fun i => allOn p (E i \ U)
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ N \ D, q i
    let loss := ∑ i ∈ D, q i *
      (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
        allOn p (E j \ (U ∪ E i)))
    let cov := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
    0 ≤ change ∧ change ≤ allOn p U * (r+s) ∧
    |change-cov| ≤ 10*allOn p U*(s + r^2 + loss)
end Avoidance
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
def absent (G : Graph n) (R : Block n) := (pairs R).filter (indep G)
variable {A b k : ℕ} {x y : ℝ}
def Ipair (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
def bigJ (c : ℕ) (P Q : Fam n) : ℝ :=
  num (P ×ˢ Q) fun UV => 3*c < 4*(UV.1 ∩ UV.2).card
def cores (P Q : Fam n) : ℝ :=
  ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
    then ((uv.1 ∩ uv.2).card : ℝ) else 0
def agreeCost (H P Q : Fam n) : ℝ :=
  1 / pwr (inside Q \ (inside P ∪ inside H)).card
def tokens (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) : Finset (Item n) :=
  Finset.univ.filter fun i =>
    i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
variable {H : Fam n} {j : ℕ} {r : Profile}
structure Row where
  rho : ℕ
  lam : ℕ
  u : ℕ
  off : ℕ
def row (y : ℝ) : Row :=
  if y ≤ 75/1000 then ⟨54,167,0,0⟩ else
  if y ≤ 16/100 then ⟨77,238,4300,2724⟩ else
  if y ≤ 25/100 then ⟨89,276,4000,2634⟩ else
  if y ≤ 33/100 then ⟨102,317,3730,2554⟩ else
  if y ≤ 40/100 then ⟨118,369,3540,2484⟩ else
  if y ≤ 46/100 then ⟨128,402,3350,2424⟩ else ⟨140,442,3200,2374⟩
def rho (y : ℝ) := ((row y).rho : ℝ)/1000
def lam (y : ℝ) := ((row y).lam : ℝ)/1000
def pad (y : ℝ) := rho y + 2/1000
def margin (y : ℝ) : Prop :=
  0 < rho y ∧ pad y ≤ 142/1000 ∧
  -2*Real.log (1-pad y)/Real.log 2 < lam y ∧ lam y - y ≤ 177/1000 ∧
  235/1000 ≤ (1+y)/2-1/100-max y (lam y)
theorem L52_aux1 (t : ℝ) (ht : 0 ≤ t) :
    1 + t + t^2/2 + t^3/6 + t^4/24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]
theorem L52_aux2 (r l : ℝ) (hl : 0 < l) (hr : 0 < 1-r)
    (h : let t := l * (693147/1000000) / 2
         (1-r)⁻¹ ≤ 1 + t + t^2/2 + t^3/6 + t^4/24) :
    -2 * Real.log (1-r) / Real.log 2 < l := by
  have ht := h.trans (L52_aux1 _ (by positivity))
  have hm := (Real.log_le_iff_le_exp (by positivity : 0 < (1-r)⁻¹)).mpr ht
  rw [Real.log_inv] at hm
  apply (div_lt_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr
  nlinarith only [hm,hl,Real.log_two_gt_d9]
set_option maxHeartbeats 6000000 in
theorem L52_aux3 (lo : -1/100 ≤ y) (hi : y ≤ 51/100) : margin y := by
  unfold margin pad rho lam row
  split_ifs <;> refine ⟨by norm_num,by norm_num,L52_aux2 _ _ (by norm_num) (by norm_num)
    (by norm_num),?_,?_⟩
  all_goals
    first
    | rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, max_le_iff]
      constructor <;> norm_num <;> linarith
    | norm_num; linarith
theorem L52 (h : Dense n b y) : margin y := by
  exact L52_aux3 h.2.2.1 h.2.2.2
def available (b : ℕ) (H : Fam n) := H ∪
  (Finset.univ.filter fun U : Block n => U.card = b+1 ∧ U.powersetCard b ⊆ H)
def packs (b : ℕ) (H : Fam n) (p : ℝ) :=
  (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
def logWt (b k : ℕ) (P : Fam n) := S (leftV P).card (k-P.card) (b-1)
def ZZ (b k : ℕ) (H : Fam n) (p : ℝ) :=
  ∑ P ∈ packs b H p, Real.exp (logWt b k P)
def bigT (n : ℕ) := powN n (21/100)
theorem L65_aux5 (hn : cutoff ≤ n) :
    1 < (n : ℝ) ∧ 1000000000000 ≤ Real.log n ∧
    Real.log n ≤ L n ∧ L n ≤ 2 * Real.log n ∧ err n = 1 / Real.log n := by
  let f : ℕ → ℕ := fun m => 2^m
  have hf : id ≤ f := fun m => Nat.lt_two_pow_self.le
  have hlo (m : ℕ) (hm : 41 ≤ m) : 2000000000000 ≤ f^[4] m := by
    have hu : (2 : ℕ)^m ≤ f^[4] m :=
      (Function.monotone_iterate_of_id_le hf (show 1 ≤ 4 by decide)) m
    exact (show 2000000000000 ≤ (2 : ℕ)^41 by norm_num).trans
      ((Nat.pow_le_pow_right (by decide : 2 > 0) hm).trans hu)
  have he := hlo 10000 (by decide)
  have hp : 2 ^ (f^[4] 10000) ≤ n := by
    change f^[5] 10000 ≤ n at hn
    rw [Function.iterate_succ_apply'] at hn
    exact hn
  have hl : 1000000000000 ≤ Real.log n := by
    have hw : (2 : ℝ) ^ (f^[4] 10000) ≤ n := by exact_mod_cast hp
    refine le_trans ?_ (Real.log_le_log (by positivity) hw)
    rw [Real.log_pow]
    have hm' : (2000000000000 : ℝ) ≤ f^[4] 10000 := by exact_mod_cast he
    nlinarith only [hm', Real.log_two_gt_d9]
  have hn' : 1 < (n : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (by omega : 1 ≤ f^[4] 10000)
      (Nat.lt_two_pow_self.trans_le hp))
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨hn',hl,?_,?_,min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  · apply (le_div_iff₀ h2).mpr
    nlinarith only [hl,Real.log_two_lt_d9]
  · apply (div_le_iff₀ h2).mpr
    nlinarith only [hl,Real.log_two_gt_d9]
theorem L66_aux1 (hn : cutoff ≤ n) :
    1000000000000 ≤ L n ∧ 3 ≤ Real.log (L n) ∧ Real.log (L n) ≤ L n / 100000 ∧
      100000000 * (L n)^2 ≤ (n : ℝ) ∧ L n * Real.log 2 = Real.log n := by
  obtain ⟨hn',hl,hL,hu,_⟩ := L65_aux5 hn
  have hh := hl.trans hL
  have hp : 0 < L n := by linarith
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨hh,?_,?_,?_,div_mul_cancel₀ _ h2.ne'⟩
  · refine le_trans ?_ (Real.log_le_log (by positivity : (0 : ℝ) < 2^5)
      (by linarith only [hh] : (2 : ℝ)^5 ≤ L n))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · have ha := Real.log_le_sub_one_of_pos (show 0 < L n / 1000000 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at ha
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000)
    linarith only [ha,hb,hh]
  · have ha : 10000 * L n ≤ Real.exp (Real.log n / 2) := by
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by positivity))
      nlinarith only [hu,hl]
    have hb := pow_le_pow_left₀ (by positivity) ha 2
    rw [pow_two (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log (by linarith)] at hb
    linarith only [hb]
theorem L66_aux2 (hn : cutoff ≤ n) (h : Dense n b y) :
    1999/1000 * L n ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * L n ∧ 0 < b ∧ b ≤ n ∧
    346/1000 * b ≤ Real.log n ∧ Real.log n ≤ 347/1000 * b := by
  obtain ⟨hl,hlo,hhi,hs,he⟩ := L66_aux1 hn
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h1 : 6 ≤ 2 * Real.log (L n) / Real.log 2 := by
    rw [le_div_iff₀ h2]
    linarith only [hlo,Real.log_two_lt_d9]
  have ht : 2 * Real.log (L n) / Real.log 2 ≤ L n / 10000 := by
    rw [div_le_iff₀ h2]
    nlinarith only [hl,hhi,Real.log_two_gt_d9]
  have hg := abs_le.mp h.1
  unfold g at hg
  have ha : 1999/1000 * L n ≤ (b : ℝ) := by linarith only [hg,ht,hl]
  have hb : (b : ℝ) ≤ 2 * L n := by linarith only [hg,h1]
  refine ⟨ha,hb,Nat.cast_pos (α := ℝ) |>.mp (by linarith only [ha,hl]),?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith only [hl,hb,hs]
  · nlinarith only [hb,hl,he,Real.log_two_gt_d9]
  · nlinarith only [ha,hl,he,Real.log_two_lt_d9]
theorem L66_aux5 (m : ℕ) (hm : 0 < m) :
    d m * 2 = (m : ℝ) * (m - 1 : ℝ) := by
  have ht := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at ht
  unfold d
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
  exact_mod_cast ht
section
open Real Finset
open Nat (cast_sub cast_pos cast_one cast_succ cast_le)
end
section
open Real Finset Function
end
def tests (b : ℕ) (H : Fam n) := (Finset.univ : Block n).powersetCard b \ H
def free (H : Fam n) (U : Block n) := pairs U \ inside H
def exceptional (b : ℕ) (H : Fam n) :=
  (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
def ordinary (b : ℕ) (H : Fam n) := tests b H \ exceptional b H
def fair (F : Fam n) := 1 / pwr F.card
def RegularB (b : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  (∀ v : Fin n, num (inside H) (fun e => v ∈ e) ≤ powN n (max 0 y + 1/10000)) ∧
  (H.card : ℝ) ≤ powN n (1+y+1/10000) ∧
  (∑ U ∈ exceptional b H, fair (free H U)) ≤ powN n (56/100)
def bias (b : ℕ) (H : Fam n) (e : Block n) :=
  2*mass (fibers b H) (fun G => indep G e) - 1
def theta (n b : ℕ) := nu n b * d b / d n
def localTheta (b : ℕ) (H : Fam n) (e : Block n) :=
  ∑ U ∈ ordinary b H with e ∈ free H U, fair (free H U)
def penalty (b : ℕ) (H : Fam n) (e : Block n) :=
  localTheta b H e * (1-(d b-1)*theta n b) + (theta n b)^2/2
def bitTilt (b : ℕ) (H : Fam n) : Prop :=
  let D := free H Finset.univ
  (∑ e ∈ D, |bias b H e + theta n b|) ≤ powN n (105/100) ∧
  ∀ h : Block n → ℝ, (∀ e ∈ D, |h e| ≤ (L n)^6/n) →
    |Real.log (av (fibers b H) (fun G =>
        Real.exp (∑ e ∈ D, if indep G e then h e else 0))) -
      (∑ e ∈ D, (h e*(1+bias b H e)/2 + (h e)^2/8))| ≤ eps n/100
def capOK (H P : Fam n) : Prop := ∀ U ∈ P, (pairs U ∩ inside H).card ≤ 4
def partWeight (b : ℕ) (H P : Fam n) : ℝ :=
  if capOK H P then
    ∏ e ∈ inside P, if e ∈ inside H then (2 : ℝ) else Real.exp (-penalty b H e)
  else 0
def normalizer (b : ℕ) (H : Fam n) (K : ℕ) (r : Profile) (R : Block n) :=
  av (shapes R K (b-1) r) (partWeight b H)
def star (U : Block n) (v : Fin n) := pairs (insert v U) \ pairs U
def stars (c : ℕ) (H P : Fam n) :=
  (P ×ˢ (Finset.univ : Block n)).filter fun uv =>
    uv.1.card = c ∧ uv.2 ∉ uv.1 ∧ Disjoint (pairs (insert uv.2 uv.1)) (inside H)
def admB (b : ℕ) (H P : Fam n) : Prop :=
  let W := inside P \ inside H
  let E := exceptional b H
  capOK H P ∧ Ipair H P ≤ powN n (55/100) ∧
  (∑ U ∈ E with ¬ Disjoint (free H U) W, fair (free H U \ W)) ≤ powN n (-1/10) ∧
  (∑ uv ∈ stars (b-1) H P,
     ∑ U ∈ E with ¬ Disjoint (free H U) (star uv.1 uv.2),
       fair (free H U ∪ star uv.1 uv.2)) ≤ powN n (-1/10)
def goodPack (b : ℕ) (H P : Fam n) : Prop :=
  (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
  num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
def chosen (b _k : ℕ) (y : ℝ) (H : Fam n) :=
  (packs b H (pad y)).filter (goodPack b H)
def HalfGood (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  ZZ b k H (pad y)/2 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P)
def Good (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  RegularB b y H ∧ ((available b H \ H).card : ℝ) ≤ powN n (53/100) ∧ HalfGood b k y H
def retained (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) :=
  (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
structure Batch (n b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop where
  hk : Base n k
  he : (fibers b H).Nonempty
  hg : Good b k y H
  ne : (retained b k y H M K).Nonempty
  params : Params n M K (b-1)
  score : bigT n - 4*Real.log n ≤ Real.log (retained b k y H M K).card + S M K (b-1)
  prof : ProfileOK n M K (b-1) r
variable {M K : ℕ}
theorem L71_aux17 (hn : cutoff ≤ n) :
    1000000 * (L n)^6 ≤ powN n (1/1000) ∧
    Real.log (L n) ≤ Real.log n / 10000 ∧ 1 ≤ L n := by
  obtain ⟨hn',hl,hL,hu,_⟩ := L65_aux5 hn
  obtain ⟨_,_,hlog,_,_⟩ := L66_aux1 hn
  have hp : 0 < (n : ℝ) := by linarith
  have hh : 0 < L n := by linarith
  refine ⟨?_,by linarith,by linarith⟩
  unfold powN
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_rpow hp]
  push_cast
  linarith only [hl,hu,hlog,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000)]
def Normal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    let a := normalizer b H K r R
    0 < a ∧ edgesIn (b-1) r / d M * (∑ e ∈ pairs R, bias b H e) - powN n (7/100)
      ≤ Real.log a
def Admitted (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    av (shapes R K (b-1) r) (fun P => if admB b H P then partWeight b H P else 0)
      ≥ (1-eps n)*normalizer b H K r R
theorem L74_aux1 (hn : cutoff ≤ n) (h : Dense n b y) :
    2 ≤ b ∧ 0 < d n ∧ 0 < nu n b ∧ 0 ≤ theta n b ∧
    100 * ((b : ℝ)+1)^2 * theta n b ≤ 1 := by
  obtain ⟨hn',hl,hL,_,_⟩ := L65_aux5 hn
  obtain ⟨hb,hb',hp,hbn,_,_⟩ := L66_aux2 hn h
  have h0 : 0 < (n : ℝ) := by linarith
  have hb2 : 2 ≤ b := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hb,hL,hl]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hb2.trans hbn
  have hd := L66_aux5 n (hp.trans_le hbn)
  have hd' : 0 < d n := by nlinarith only [hd,hn2]
  have hnu : 0 < nu n b := by rw [h.2.1]; exact Real.rpow_pos_of_pos h0 _
  have hs : 0 ≤ d b := Nat.cast_nonneg _
  refine ⟨hb2,hd',hnu,div_nonneg (mul_nonneg hnu.le hs) hd'.le,?_⟩
  have hbb : d b ≤ ((b : ℝ)+1)^2 := by
    nlinarith only [L66_aux5 b hp,Nat.cast_nonneg (α := ℝ) b]
  have hL' : 1 ≤ L n := by linarith
  have hu : 400*((b : ℝ)+1)^2 * d b ≤ powN n (1/1000) := by
    have hm : (b : ℝ)+1 ≤ 3 * L n := by linarith
    have ht := pow_le_pow_left₀ (by positivity) hm 4
    have hr := pow_le_pow_right₀ hL' (by decide : 4 ≤ 6)
    linarith only [ht,hr,(L71_aux17 hn).1,
      mul_le_mul_of_nonneg_left hbb (sq_nonneg ((b : ℝ)+1)),pow_nonneg (by linarith : 0 ≤ L n) 4]
  have hv : powN n (1/1000)*nu n b ≤ (n : ℝ)^2 := by
    rw [h.2.1]
    unfold powN
    rw [← Real.rpow_add h0,← Real.rpow_natCast (n : ℝ) 2]
    apply Real.rpow_le_rpow_of_exponent_le hn'.le
    push_cast
    linarith only [h.2.2.2]
  unfold theta
  rw [← mul_div_assoc,div_le_iff₀ hd']
  nlinarith only [hd,hn2,hv,mul_le_mul_of_nonneg_right hu hnu.le]
theorem L74_aux2 {e : Block n} {i : ℕ} (he : e.card = i) (b : ℕ)
    (A : Fam n) (ha : ∀ U ∈ A, U.card = b ∧ e ⊆ U) :
    A.card ≤ (n-i).choose (b-i) := by
  have hc : ((Finset.univ \ e : Block n).powersetCard (b-i)).card =
      (n-i).choose (b-i) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,he]
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun U => U \ e) ?_ ?_
  · intro U hU
    obtain ⟨hc,hs⟩ := ha U hU
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro u hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hu).2⟩
    rw [Finset.card_sdiff_of_subset hs,hc,he]
  · intro U hU V hV hv
    exact (Finset.sdiff_union_of_subset (ha U hU).2).symm.trans
      ((congrArg (fun W : Block n => W ∪ e) hv).trans (Finset.sdiff_union_of_subset (ha V hV).2))
theorem L74_aux3 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    {e : Block n} (he : e.card = 2) :
    0 ≤ localTheta b H e ∧ localTheta b H e ≤ 2 * theta n b := by
  obtain ⟨hb,hd,_,_,_⟩ := L74_aux1 hn h
  let A := (ordinary b H).filter fun U => e ∈ free H U
  have ht (U : Block n) (hU : U ∈ A) : U.card = b ∧ e ⊆ U ∧
      (pairs U ∩ inside H).card ≤ 1 := by
    obtain ⟨ho,he'⟩ := Finset.mem_filter.mp hU
    obtain ⟨ht,hx⟩ := Finset.mem_sdiff.mp ho
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
    have hu := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he').1).1
    exact ⟨hc,hu,by
      by_contra! h'
      exact hx (Finset.mem_filter.mpr ⟨ht,h'⟩)⟩
  have ha := L74_aux2 he b A (fun U hU => ⟨(ht U hU).1,(ht U hU).2.1⟩)
  have hpow : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have hu (U : Block n) (hU : U ∈ A) : fair (free H U) ≤ 2 / pwr (b.choose 2) := by
    have h1 := Finset.card_sdiff_add_card_inter (pairs U) (inside H)
    have h2 := (ht U hU).2.2
    have hc : (pairs U).card = b.choose 2 := by rw [pairs,Finset.card_powersetCard,(ht U hU).1]
    have hv : b.choose 2 ≤ (free H U).card + 1 := by unfold free; omega
    unfold fair pwr
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,
      ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hv
  have heq : ((n-2).choose (b-2) : ℝ)*d n = (n.choose b : ℝ)*d b := by
    unfold d
    rw [mul_comm]
    exact_mod_cast (Nat.choose_mul (n := n) hb).symm
  have hnu : nu n b = (n.choose b : ℝ)/pwr (b.choose 2) := by
    unfold nu d pwr
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_natCast,div_eq_mul_inv]
  refine ⟨Finset.sum_nonneg fun _ _ => by unfold fair pwr; positivity,?_⟩
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ha) (by positivity)).trans ?_
  unfold theta
  rw [hnu]
  field_simp
  linarith only [heq]
theorem L74_aux4 (b : ℕ) (H P : Fam n) (hp : capOK H P) :
    partWeight b H P = Real.exp
      (∑ e ∈ inside P, if e ∈ inside H then Real.log 2 else -penalty b H e) := by
  rw [partWeight,if_pos hp,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  split
  · rw [Real.exp_log (by norm_num)]
  rfl
theorem L74_aux5 (b : ℕ) (H P : Fam n) : 0 ≤ partWeight b H P := by
  by_cases hp : capOK H P
  · rw [L74_aux4 b H P hp]
    exact (Real.exp_pos _).le
  rw [partWeight,if_neg hp]
theorem L74_aux6 (P : Fam n) {e : Block n} (he : e ∈ inside P) : e.card = 2 := by
  obtain ⟨U,_,hu⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_powersetCard.mp hu).2
theorem L74_aux7 {R : Block n} {c K : ℕ} {P : Fam n}
    (hp : P ∈ shapes R K c r) (v : Fin n) :
    ((P.filter fun U => v ∈ U).card ≤ 1) ∧
    (unionV (P.filter fun U => v ∈ U)).card ≤ c := by
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨⟨hd,_,_,hw⟩,_⟩ := hp
  have ht : (P.filter fun U => v ∈ U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro U hu V hv
    by_contra h
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    exact Finset.disjoint_left.mp (hd hu'.1 hv'.1 h) hu'.2 hv'.2
  refine ⟨ht,Finset.card_biUnion_le.trans ?_⟩
  refine le_trans (Finset.sum_le_sum (s := P.filter fun U => v ∈ U)
    (fun U hu => (hw U (Finset.mem_filter.mp hu).1).2)) ?_
  rw [Finset.sum_const,smul_eq_mul]
  simpa using Nat.mul_le_mul_right c ht
theorem L74_aux8 {R : Block n} {c K : ℕ} {P : Fam n}
    (hp : P ∈ shapes R K c r) (σ : Equiv.Perm (Fin n)) (hσ : σ.finsetCongr R = R) :
    σ.finsetCongr.finsetCongr P ∈ shapes R K c r := by
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨⟨hd,hu,hc,hw⟩,hr⟩ := hp
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and,
    Equiv.finsetCongr_apply,Finset.card_map]
  refine ⟨⟨?_,?_,hc,?_⟩,?_⟩
  · intro U hU V hV hne
    obtain ⟨A,ha,rfl⟩ := Finset.mem_map.mp hU
    obtain ⟨B,hb,rfl⟩ := Finset.mem_map.mp hV
    exact (Finset.disjoint_map σ.toEmbedding).mpr (hd ha hb (by intro h; subst B; exact hne rfl))
  · have he : unionV (P.map σ.finsetCongr.toEmbedding) = σ.finsetCongr (unionV P) := by
      ext u
      rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
      simp only [unionV,Finset.mem_biUnion,id_eq]
      constructor
      · rintro ⟨U,hU,hu⟩
        obtain ⟨V,hV,rfl⟩ := Finset.mem_map.mp hU
        exact ⟨V,hV,Finset.mem_map_equiv.mp hu⟩
      · rintro ⟨V,hV,hu⟩
        exact ⟨σ.finsetCongr V,Finset.mem_map.mpr ⟨V,hV,rfl⟩,Finset.mem_map_equiv.mpr hu⟩
    rw [he,hu,hσ]
  · intro U hU
    obtain ⟨A,ha,rfl⟩ := Finset.mem_map.mp hU
    simpa only [Equiv.coe_toEmbedding,Equiv.finsetCongr_apply,Finset.card_map] using hw A ha
  · intro i hi
    rw [Finset.filter_map,Finset.card_map]
    simpa only [Function.comp_def,Equiv.coe_toEmbedding,Equiv.finsetCongr_apply,Finset.card_map]
      using hr i hi
theorem L74_aux9 {R : Block n} {c K : ℕ} {P : Fam n}
    (hp : P ∈ shapes R K c r) {v w : Fin n} (hv : v ∈ R) (hw : w ∈ R) :
    let S := (Equiv.swap v w).finsetCongr.finsetCongr
    S P ∈ shapes R K c r ∧ S (S P) = P := by
  intro S
  let σ := Equiv.swap v w
  have h1 : σ.finsetCongr R = R := by
    ext u
    change u ∈ R.map σ.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    have hs : σ.symm u = Equiv.swap v w u := rfl
    rw [hs,Equiv.swap_apply_def]
    split_ifs <;> grind
  refine ⟨L74_aux8 hp σ h1,?_⟩
  change σ.finsetCongr.finsetCongr (σ.finsetCongr.finsetCongr P) = P
  have hs : σ.finsetCongr.finsetCongr.symm = σ.finsetCongr.finsetCongr := by
    rw [Equiv.finsetCongr_symm,Equiv.finsetCongr_symm]
    rfl
  exact hs ▸ σ.finsetCongr.finsetCongr.symm_apply_apply P
theorem L74_aux10 {R : Block n} {c K : ℕ} {P : Fam n}
    (hp : P ∈ shapes R K c r) (v w : Fin n) (D : Fam n) (t : ℕ)
    (ht : ∀ U ∈ P, (pairs U ∩ D).card ≤ t) :
    ((inside P \ inside ((Equiv.swap v w).finsetCongr.finsetCongr P)) ∩ D).card ≤ 2*t := by
  let A := P.filter fun U => v ∈ U
  let B := P.filter fun U => w ∈ U
  let F := fun U : Block n => pairs U ∩ D
  have hs : (inside P \ inside ((Equiv.swap v w).finsetCongr.finsetCongr P)) ∩ D ⊆
      (A ∪ B).biUnion F := by
    intro e he
    obtain ⟨hs,hd⟩ := Finset.mem_inter.mp he
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨U,hU,h⟩ := Finset.mem_biUnion.mp h1
    refine Finset.mem_biUnion.mpr ⟨U,?_,Finset.mem_inter.mpr ⟨h,hd⟩⟩
    by_cases hv : v ∈ U
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hU,hv⟩))
    by_cases hw : w ∈ U
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hU,hw⟩))
    have heq : (Equiv.swap v w).finsetCongr U = U := by
      ext u
      rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
      change Equiv.swap v w u ∈ U ↔ _
      rw [Equiv.swap_apply_def]
      split_ifs <;> grind
    apply False.elim
    apply h2
    exact Finset.mem_biUnion.mpr ⟨U, Finset.mem_map.mpr ⟨U,hU,heq⟩,h⟩
  have ht' (U) (hu : U ∈ A ∪ B) : (F U).card ≤ t := by
    apply ht
    rcases Finset.mem_union.mp hu with h|h <;> exact (Finset.mem_filter.mp h).1
  have hc : (A ∪ B).card ≤ 2 :=
    (Finset.card_union_le A B).trans (Nat.add_le_add (L74_aux7 hp v).1 (L74_aux7 hp w).1)
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum ht').trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc
theorem L74_aux11 (H : Fam n) (v w : Fin n) (U : Block n)
    (h1 : v ∈ U → ∀ u ∈ U, ∀ e ∈ H, w ∈ e → u ∉ e)
    (h2 : w ∈ U → ∀ u ∈ U, ∀ e ∈ H, v ∈ e → u ∉ e) :
    pairs ((Equiv.swap v w).finsetCongr U) ∩ H ⊆ pairs U ∩ H := by
  intro e he
  obtain ⟨he',hi⟩ := Finset.mem_inter.mp he
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he'
  have ht (x : Fin n) (hx : x ∈ e) : Equiv.swap v w x ∈ U := Finset.mem_map_equiv.mp (hs hx)
  refine Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hc⟩,hi⟩
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
  have ha := ht a (by simp)
  have hb := ht b (by simp)
  rw [Equiv.swap_apply_def] at ha hb
  have h1' (hv : v ∈ U) (u) (hu : u ∈ U) := h1 hv u hu _ hi
  have h2' (hw : w ∈ U) (u) (hu : u ∈ U) := h2 hw u hu _ hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at h1' h2'
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  split_ifs at ha hb <;> grind
theorem L74_aux12 {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) (x : ℝ)
    (hf : ∀ i ∈ s, ((f i).card : ℝ) ≤ x) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ)*x := by
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hf
theorem L74_aux13 (h : Dense n b y) (hn : cutoff ≤ n)
    (u : Batch n b k y H M K r) {R : Block n} (hr : R.card = M)
    {P : Fam n} (hp : P ∈ shapes R K (b-1) r) (v : Fin n) :
    ∃ D : Block n, D ⊆ R ∧ (n : ℝ)/2 ≤ D.card ∧ (M : ℝ)-n/10000000 ≤ D.card ∧
      (M : ℝ) - 5*b*powN n (max 0 y + 1/10000) ≤ D.card ∧ ∀ w ∈ D,
      (∀ U ∈ P, v ∈ U → w ∉ U) ∧
      (∀ U ∈ P, v ∈ U → ∀ t ∈ U, ∀ e ∈ inside H, w ∈ e → t ∉ e) ∧
      (∀ U ∈ P, w ∈ U → ∀ t ∈ U, ∀ e ∈ inside H, v ∈ e → t ∉ e) := by
  let A (t : Fin n) := unionV (P.filter fun U => t ∈ U)
  let N (t : Fin n) := unionV ((inside H).filter fun e => t ∈ e)
  let d := powN n (max 0 y + 1/10000)
  have hd : 0 ≤ d := by unfold d powN; positivity
  have ha (t : Fin n) : ((A t).card : ℝ) ≤ b :=
    Nat.cast_le.mpr ((L74_aux7 hp t).2.trans (Nat.sub_le _ _))
  have hn' (t : Fin n) : ((N t).card : ℝ) ≤ d*2 := by
    let S := (inside H).filter fun e => t ∈ e
    have h1 : (S.card : ℝ) ≤ d := by
      have he : (S.card : ℝ) = num (inside H) (fun e => t ∈ e) := by
        unfold num S
        congr 2
        ext; simp
      rw [he]
      exact u.hg.1.1 t
    refine le_trans (L74_aux12 S id 2 ?_) (mul_le_mul_of_nonneg_right h1 (by norm_num))
    intro e he
    have heq := L74_aux6 H (Finset.mem_filter.mp he).1
    change (e.card : ℝ) ≤ 2
    rw [heq]
    norm_num
  let B := A v ∪ ((A v).biUnion N ∪ (N v).biUnion A)
  have hB : (B.card : ℝ) ≤ (b : ℝ) + b*(d*2) + d*2*b := by
    have h1 := (L74_aux12 (A v) N _ (fun i _ => hn' i)).trans
      (mul_le_mul_of_nonneg_right (ha v) (by positivity))
    have h2 := (L74_aux12 (N v) A _ (fun i _ => ha i)).trans
      (mul_le_mul_of_nonneg_right (hn' v) (by positivity))
    have h3 (X Y : Block n) : ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ)+Y.card := by
      exact_mod_cast Finset.card_union_le X Y
    unfold B
    linarith only [h1,h2,ha v,h3 ((A v).biUnion N) ((N v).biUnion A),
      h3 (A v) ((A v).biUnion N ∪ (N v).biUnion A)]
  have hb' : (M : ℝ) - 5*b*d ≤ ((R \ B).card : ℝ) := by
    have h1 : 1 ≤ d := Real.one_le_rpow (L65_aux5 hn).1.le
      (by linarith only [le_max_left (0 : ℝ) y])
    have h5 : ((R \ B).card : ℝ) + ((R ∩ B).card : ℝ) = M := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter R B).trans hr
    have h6 : ((R ∩ B).card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_right)
    linarith only [h5,h6,hB,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) b)]
  refine ⟨R \ B, Finset.sdiff_subset,?_⟩
  suffices hc : (M : ℝ) - n/10000000 ≤ ((R \ B).card : ℝ) by
    have h4 : 85*(n : ℝ) ≤ 100*(M : ℝ) := by exact_mod_cast u.params.1
    refine ⟨by linarith only [hc,h4,Nat.cast_nonneg (α := ℝ) n],hc,hb',?_⟩
    intro w hw
    have he := (Finset.mem_sdiff.mp hw).2
    have ht {X : Fam n} {t : Fin n} {U} (hU : U ∈ X) (hu : t ∈ U) {a : Fin n} (ha : a ∈ U) :
        a ∈ unionV (X.filter fun V => t ∈ V) :=
      Finset.mem_biUnion.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,hu⟩,ha⟩
    refine ⟨fun U hU hv hw => he (Finset.mem_union.mpr (Or.inl (ht hU hv hw))),?_,?_⟩
    · intro U hU hv t ht' e he' hw' he''
      exact he (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_biUnion.mpr ⟨t,ht hU hv ht',ht he' he'' hw'⟩)))))
    · intro U hU hw' t ht' e he' hv he''
      exact he (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
        (Finset.mem_biUnion.mpr ⟨t,ht he' hv he'',ht hU ht' hw'⟩)))))
  · have h0 := (L65_aux5 hn).1
    have h1 : 1 ≤ d := Real.one_le_rpow h0.le
      (by linarith only [le_max_left (0 : ℝ) y])
    have h2 : powN n (1/1000) * d ≤ (n : ℝ) := by
      unfold d powN
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < n)]
      refine le_trans (Real.rpow_le_rpow_of_exponent_le h0.le ?_) (Real.rpow_one _).le
      have ht : max 0 y ≤ 51/100 := max_le (by norm_num) h.2.2.2
      linarith
    have h3 : 100000000*(b : ℝ) ≤ powN n (1/1000) := by
      have he := (L71_aux17 hn).2.2
      have hy := pow_le_pow_right₀ he (by decide : 2 ≤ 6)
      have hl := (L66_aux1 hn).1
      nlinarith only [(L66_aux2 hn h).2.1,hy,(L71_aux17 hn).1,he,hl]
    have h4 : 85*(n : ℝ) ≤ 100*(M : ℝ) := by exact_mod_cast u.params.1
    have h5 : ((R \ B).card : ℝ) + ((R ∩ B).card : ℝ) = M := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter R B).trans hr
    have h6 : ((R ∩ B).card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_right)
    linarith only [h0,h2,h4,h5,h6,hB,mul_le_mul_of_nonneg_right h3 hd,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) b)]
theorem L74_aux14 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {R : Block n} (hr : R.card = M)
    (f : Fam n → ℝ) (hf : ∀ P, 0 ≤ f P)
    (hswap : ∀ {P : Fam n}, P ∈ shapes R K (b-1) r → ∀ {v w : Fin n}, v ∈ R → w ∈ R →
      (∀ U ∈ P, v ∈ U → ∀ t ∈ U, ∀ e ∈ inside H, w ∈ e → t ∉ e) →
      (∀ U ∈ P, w ∈ U → ∀ t ∈ U, ∀ e ∈ inside H, v ∈ e → t ∉ e) →
      f P ≤ 1024 * f ((Equiv.swap v w).finsetCongr.finsetCongr P))
    {e : Block n} (he : e.card = 2) :
    let S := shapes R K (b-1) r
    (n : ℝ)/2 * (∑ P ∈ S with e ∈ inside P, f P) ≤
      1024 * b * (∑ P ∈ S, f P) := by
  intro S
  obtain ⟨a,v,hav,rfl⟩ := Finset.card_eq_two.mp he
  by_cases hv : v ∈ R
  · let T (w : Fin n) := (Equiv.swap v w).finsetCongr.finsetCongr
    let g (P : Fam n) (w : Fin n) :=
      if w ∈ unionV (P.filter fun U => a ∈ U) then 1024 * f P else 0
    have hg (P w) : 0 ≤ g P w := by
      unfold g
      split
      · exact mul_nonneg (by norm_num) (hf P)
      exact le_rfl
    have hlow (P : Fam n) (hp : P ∈ S) (he : ({a,v} : Block n) ∈ inside P) :
        (n : ℝ)/2 * f P ≤ ∑ w ∈ R, g (T w P) w := by
      obtain ⟨D,hd,hc,_,_,ht⟩ := L74_aux13 h hn u hr hp v
      refine le_trans (mul_le_mul_of_nonneg_right hc (hf P)) ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => hg _ _))
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hw',h1,h2⟩ := ht w hw
      obtain ⟨V,hV,ht⟩ := Finset.mem_biUnion.mp he
      have hs := (Finset.mem_powersetCard.mp ht).1
      have ha : a ∈ V := hs (by simp)
      have hv' : v ∈ V := hs (by simp)
      have haw : a ≠ w := by intro hh; exact hw' V hV hv' (hh ▸ ha)
      have hh : w ∈ unionV ((T w P).filter fun U => a ∈ U) := by
        let σ := Equiv.swap v w
        have hmem : σ.finsetCongr V ∈ T w P := Finset.mem_map.mpr ⟨V,hV,rfl⟩
        have ha' : a ∈ σ.finsetCongr V :=
          Finset.mem_map.mpr ⟨a,ha, Equiv.swap_apply_of_ne_of_ne hav haw⟩
        have hw'' : w ∈ σ.finsetCongr V := Finset.mem_map.mpr ⟨v,hv', Equiv.swap_apply_left v w⟩
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨hmem,ha'⟩,hw''⟩
      unfold g
      rw [if_pos hh]
      exact hswap hp hv (hd hw) h1 h2
    have hhi (P : Fam n) (hp : P ∈ S) : (∑ w ∈ R, g P w) ≤ 1024 * b * f P := by
      let A := unionV (P.filter fun U => a ∈ U)
      have hc : (R.filter (fun w => w ∈ A)).card ≤ b := by
        refine (Finset.card_le_card (show R.filter (fun w => w ∈ A) ⊆ A from
          fun w hw => (Finset.mem_filter.mp hw).2)).trans ?_
        exact (L74_aux7 hp a).2.trans (Nat.sub_le _ _)
      unfold g
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have hx := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (hf P)
      unfold A at hx
      linarith only [hx]
    rw [Finset.mul_sum,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun P hP => hlow P
      (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2)) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => hg _ _))) ?_
    refine le_trans ?_ (Finset.sum_le_sum hhi)
    rw [Finset.sum_comm,Finset.sum_comm (s := S)]
    apply Finset.sum_le_sum
    intro w hw
    have hm (P) (hp : P ∈ S) : T w P ∈ S := (L74_aux9 hp hv hw).1
    have hi (P) (hp : P ∈ S) : T w (T w P) = P := (L74_aux9 hp hv hw).2
    exact le_of_eq (Finset.sum_nbij' (T w) (T w) hm hm hi hi (fun _ _ => rfl))
  · have hzero : (S.filter fun P => ({a,v} : Block n) ∈ inside P) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨P,hP⟩
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hP
      obtain ⟨V,hV,ht⟩ := Finset.mem_biUnion.mp he
      simp only [S,shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
      apply hv
      rw [← hp.1.2.1]
      exact Finset.mem_biUnion.mpr ⟨V,hV,(Finset.mem_powersetCard.mp ht).1 (by simp)⟩
    rw [hzero,Finset.sum_empty,mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hf _)
set_option maxHeartbeats 800000 in
theorem L74_aux24 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) :
    1024 * b * ((inside H).card : ℝ) ≤ (n : ℝ)/2 * powN n (52/100) := by
  obtain ⟨hn',hl,hL,_,_⟩ := L65_aux5 hn
  have hp : 0 < (n : ℝ) := by linarith
  have hh : 1 ≤ L n := by linarith
  obtain ⟨G,hG⟩ := u.he
  simp only [fibers,fiber,Finset.mem_filter] at hG
  have he (V : Block n) (hv : V ∈ H) : ((pairs V).card : ℝ) ≤ (b : ℝ)^2 := by
    rw [← hG.2] at hv
    rw [pairs,Finset.card_powersetCard,(Finset.mem_filter.mp hv).2.1]
    exact_mod_cast Nat.choose_le_pow b 2
  have hc := L74_aux12 H pairs _ he
  have ht : 2048 * (b : ℝ)^3 ≤ powN n (1/1000) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b) (L66_aux2 hn h).2.1 3
    have h2 := pow_le_pow_right₀ hh (by decide : 3 ≤ 6)
    linarith only [h1,h2,(L71_aux17 hn).1,pow_nonneg (by linarith : 0 ≤ L n) 3]
  have h1 := mul_le_mul ht u.hg.1.2.1 (by positivity) (by unfold powN; positivity)
  have h2 : powN n (1/1000) * powN n (1+y+1/10000) ≤ (n : ℝ)*powN n (52/100) := by
    unfold powN
    rw [← Real.rpow_add hp,show (n : ℝ)*(n : ℝ)^((52:ℝ)/100) =
        (n : ℝ)^((1:ℝ)+52/100) by rw [Real.rpow_add hp, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [h.2.2.2])
  unfold inside
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) b)]
theorem L74_aux25 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {R : Block n} (hr : R.card = M)
    (f : Fam n → ℝ) (hf : ∀ P, 0 ≤ f P)
    (hswap : ∀ {P : Fam n}, P ∈ shapes R K (b-1) r → ∀ {v w : Fin n}, v ∈ R → w ∈ R →
      (∀ U ∈ P, v ∈ U → ∀ t ∈ U, ∀ e ∈ inside H, w ∈ e → t ∉ e) →
      (∀ U ∈ P, w ∈ U → ∀ t ∈ U, ∀ e ∈ inside H, v ∈ e → t ∉ e) →
      f P ≤ 1024 * f ((Equiv.swap v w).finsetCongr.finsetCongr P)) :
    let S := shapes R K (b-1) r
    (∑ P ∈ S, f P * Ipair H P) ≤
      powN n (52/100) * ∑ P ∈ S, f P := by
  intro S
  have hp : (0 : ℝ) < n := by linarith only [(L65_aux5 hn).1]
  have hu (e : Block n) (he : e ∈ inside H) :
      (n : ℝ)/2 * (∑ P ∈ S with e ∈ inside P, f P) ≤
        1024*b * ∑ P ∈ S, f P := L74_aux14 hn h u hr f hf hswap (L74_aux6 H he)
  have hs := Finset.sum_le_sum hu
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hs
  simp only [Finset.sum_filter] at hs
  rw [Finset.sum_comm] at hs
  have he (P : Fam n) : (∑ e ∈ inside H, if e ∈ inside P then f P else 0) =
      f P * Ipair H P := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.filter_mem_eq_inter,mul_comm]
    rfl
  simp only [he] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ)/2)
  have h0 := Finset.sum_nonneg (s := S) (fun P _ => hf P)
  linarith only [hs,mul_le_mul_of_nonneg_right (L74_aux24 hn h u) h0]
section
open Finset Real
open _root_ renaming pow_le_pow_right₀->por,pow_le_pow_left₀->pol,sq_nonneg->sqn,mul_nonneg->mpo,nsmul_eq_mul->nsm,le_trans->ltz,le_of_mul_le_mul_left->lml,div_le_iff₀->dle,if_pos->ip,if_neg->ine,mul_le_mul->mmx,le_of_eq->loe,mul_assoc->ma,mul_comm->mc,one_le_pow₀->olo,mul_div_assoc->md,add_le_add->aa,le_div_iff₀->ld,pow_nonneg->pnn,div_le_div_of_nonneg_right->dlr,le_add_of_nonneg_right->ar,le_add_of_nonneg_left->al,mul_zero->mz,mul_one->mo,div_nonneg->dn,div_mul_cancel₀->dc,Real->rr,Nat->nn,le_rfl->lr,one_mul->om
lemma L74_s1 {a b c:rr}:a<=b->0<=c->a*c<=b*c:=mul_le_mul_of_nonneg_right
lemma L74_s2 {a b c:rr}:a<=b->0<=c->c*a<=c*b:=mul_le_mul_of_nonneg_left
open Finset renaming mem_biUnion->mb,mem_inter->mi,mem_map->mm,mem_filter->mf,mem_powersetCard->mpc,sum_le_sum->sl,sum_nonneg->sn,sum_const->sc,card_le_card->cc,mem_sdiff->ms,sum_add_distrib->sa,card_union_le->cu,mem_union->mu,mem_insert->mti,sum_filter->sf,card_powersetCard->cp,filter_mem_eq_inter->fm,eq_of_subset_of_card_le->es,sum_congr->sg,card_pos->pc,sum_comm->sm,mul_sum->msu,inter_subset_right->ir,sdiff_union_of_subset->su,card_le_card_of_injOn->ci,card_insert_of_notMem->cnm,card_sdiff_of_subset->cs,mem_map_equiv->me,disjoint_left->dl,card_eq_two->ct,sum_eq_zero->sz,subset_univ->sv,single_le_sum->ssu,card_map->cpp,not_subset->nsu
open _root_.Nat renaming cast_le->cl,cast_nonneg->cn,choose_one_right->co,cast_pos->nz,sub_le->ns,choose_pos->nc,choose_mul->cm,eq_zero_of_le_zero->ez,cast_one->no,cast_add->na,mul_le_mul_right->nmr
open Real renaming rpow_le_rpow_of_exponent_le-> re,rpow_add-> ra,rpow_mul_natCast-> rm,log_le_sub_one_of_pos->lp,exp_pos->ep,rpow_pos_of_pos->rp,le_log_iff_exp_le->llp
open Equiv renaming swap->sw,swap_apply_of_ne_of_ne->swn,finsetCongr_apply->ef,swap_apply_def->sd,swap_apply_right->sr,swap_apply_left->se,coe_toEmbedding->ce
open OMA.S_erdos_1156 renaming inside->ii,Block->bl,pairs->ps,unionV->uv,shapes->sh,powN->pn,cutoff->cf,edgesIn->ei,partWeight->pw,Dense->de,Batch->ba,Fam->fa,theta->th,localTheta->lc,capOK->ok,penalty->py,Profile->pff
variable {R:bl n}{P D:fa n}(hn:cf<=n) (h:de n b y) (u:ba n b k y H M K r) (hr:#R=M)
lemma L74_s3 {c:nn}:P∈sh R K c r ↔ (disj P∧uv P=R∧#P=K∧∀ U∈P,1<=#U∧#U<=c)∧∀ i∈Icc 1 c,#(P.filter fun U=>#U=i)=r i:=by
 simp[sh,bins]
lemma L74_s4 (R:cf<=n):1<(n:rr)∧10^14<=L n∧6<=(n:rr)∧10000000*(L n)^6<=pn n (1/1000):=by
 have X (i:nn):i<=2^i:=Nat.lt_two_pow_self.le
 have lo (i:nn)(x:nn):x<=(fun m:nn=>2^m)^[i] x:=by
  induction i with
  | zero=>exact lr
  | succ i Q=>
   rw[Function.iterate_succ_apply'];exact Q.trans (X _)
 have P (x:nn)(O:50<=x) (Z:(fun m:nn=>2^m)^[5] x<=n):∃ m:nn,2^m<=n∧(10:rr)^14<=m:=by
  rw[Function.iterate_succ_apply',Function.iterate_succ_apply'] at Z;refine⟨_,Z,?_⟩;exact (by norm_num:(10:rr)^14<=↑(2^50:nn)).trans (cl.mpr (Nat.pow_le_pow_right (by decide) (O.trans (lo 3 x))))
 have⟨m,W,Y⟩:=P 10000 (by decide) R
 have N:(6:rr)<=n:=by
  have V:(m:rr)<=n:=cl.mpr ((X m).trans W);linarith
 have J:1<(n:rr):=by linarith
 have V:=log_two_gt_d9
 have U:10^14<=L n:=by
  refine Y.trans ?_;rw[L,ld (by linarith)];have Z:=log_le_log (by positivity:(0:rr)<2^m) (show (2:rr)^m<=n by exact_mod_cast W);rwa[log_pow] at Z
 refine⟨J,U,N,?_⟩
 have I:L n/20000<=exp (log n/12000):=by
  have Y:L n*log 2=log n:=dc _ (by linarith);nlinarith[add_one_le_exp (log n/12000)]
 have T:=pol (by linarith) I 12;rw[←exp_nat_mul,show (↑(12:nn):rr)*(log n/12000)=log n*(1/1000) by ring,←rpow_def_of_pos (by linarith:0<(n:rr))] at T;refine ltz ?_ T
 nlinarith only[L74_s1 (pol (by norm_num) U 6) (pnn (by linarith:0<=L n) 6),pnn (by linarith:0<=L n) 6]
open OMA.S_erdos_1156 renaming L74_s1->mr,L74_s2->ml,L74_s3->sp,L74_s4->bn
lemma L74_s5 (X:cf<=n)(h:de n b y):6<=(b:rr)∧(b:rr)<=2*L n∧0<b∧b<=n:=by
 have⟨R,Q,_⟩:=bn X;have P:=log_two_gt_d9;have W:=log_two_lt_d9;have V:=lp (show 0<L n/10 by linarith);rw[log_div (by linarith) (by norm_num)] at V
 have O:2*log (L n)/log 2<=L n:=by
  rw[dle (by linarith)];nlinarith[lp (by norm_num:(0:rr)<10)]
 have N:3<=2*log (L n)/log 2:=by
  rw[ld (by linarith)];have Z:=log_le_log (by norm_num:(0:rr)<2^2) (show 2^2<=L n by linarith);rw[log_pow] at Z;push_cast at Z;linarith
 have⟨U,T⟩:=abs_le.mp h.1;unfold g at U T;refine⟨by linarith,by linarith,nz (α:=rr)|>.mp (by linarith),?_⟩;by_contra! Y;have Z:=h.2.1;rw[nu,Nat.choose_eq_zero_of_lt Y,Nat.cast_zero,zero_mul] at Z;exact (rp (by linarith:0<(n:rr)) _).ne Z
lemma L74_s6 (m:nn)(Y:0< m):2*d m=(m:rr)*(m-1):=by
 have Z:=cm (n:=m) (k:=2) (s:=1) (by decide);simp only[co,show (2:nn)-1=1 by rfl] at Z;unfold d;rw[←no (R:=rr),←Nat.cast_sub Y,mc];exact_mod_cast Z
lemma L74_s7 (V:cf<=n)(h:de n b y):2<=b∧0<d n∧0<nu n b∧0<=th n b:=by
 have⟨U,Q,P,_⟩:=bn V;have⟨O,T,N,W⟩:=L74_s5 V h;have Z:2<=b:=by exact_mod_cast (show (2:rr)<=b by linarith)
 have Y:0<d n:=nz.mpr (nc (Z.trans W));have X:0<nu n b:=by rw[h.2.1];exact rp (by linarith:(0:rr)<n) _
 have R:0<=d b:=cn _;refine⟨Z,Y,X,dn (mpo X.le R) Y.le⟩
lemma L74_s8 {e:bl n}{i:nn}(T:#e=i)(b:nn)(A:fa n)(Z:∀ U∈A,#U=b∧e⊆U):#A<=(n-i).choose (b-i):=by
 have Y:#((univ\e:bl n).powersetCard (b-i))=(n-i).choose (b-i):=by
  rw[cp,cs (sv _),card_univ,Fintype.card_fin,T]
 rw[←Y];refine ci (fun U=>U\e) ?_ ?_
 ·intro U X;have⟨Y,R⟩:=Z U X;refine mpc.mpr ⟨?_,?_⟩
  ·exact sdiff_subset_sdiff (sv _) (Subset.refl _)
  rw[cs R,Y,T]
 ·intro U X V Q P;exact (su (Z U X).2).symm.trans ((congrArg (fun W:bl n=>W∪e) P).trans (su (Z V Q).2))
lemma L74_s9 (b:nn)(H P:fa n)(Z:ok H P):pw b H P=exp (∑ e∈ii P,if e∈ii H then log 2 else -py b H e):=by
 rw[pw,ip Z,exp_sum];apply prod_congr rfl;intro e _;split
 ·rw[exp_log (by norm_num)]
 rfl
lemma L74_s10 (P:fa n){e:bl n}(Z:e∈ii P):#e=2:=by
 have⟨U,_,Y⟩:=mb.mp Z;exact (mpc.mp Y).2
lemma L74_s11 {c K:nn}(X:P∈sh R K c r)(v:Fin n):(#(P.filter fun U=>v∈U)<=1)∧#(uv (P.filter fun U=>v∈U))<=c:=by
 rw[sp] at X;have⟨⟨T,_,_,Q⟩,_⟩:=X
 have W:#(P.filter fun U=>v∈U)<=1:=by
  apply card_le_one.mpr;intro U Z V Y;simp only[mf] at Z Y;by_contra h;exact dl.mp (T Z.1 Y.1 h) Z.2 Y.2
 refine⟨W,card_biUnion_le.trans ?_⟩;refine ltz (sl (s:=P.filter fun U=>v∈U) (fun U Z=>(Q U (mf.mp Z).1).2)) ?_;rw[sc,smul_eq_mul];simpa using nmr c W
lemma L74_s12 {c K:nn}(Q:P∈sh R K c r)(σ:Equiv.Perm (Fin n))(hσ:σ.finsetCongr R=R):σ.finsetCongr.finsetCongr P∈sh R K c r:=by
 rw[sp] at Q;have⟨⟨O,Z,N,J⟩,I⟩:=Q;simp only[sp,ef,cpp];refine⟨⟨?_,?_,N,?_⟩,?_⟩
 ·intro U Y V X W;obtain⟨A,T,rfl⟩:=mm.mp Y;obtain⟨B,G,rfl⟩:=mm.mp X;exact (disjoint_map σ.toEmbedding).mpr (O T G (by intro h;subst B;exact W rfl))
 ·have F:uv (P.map σ.finsetCongr.toEmbedding)=σ.finsetCongr (uv P):=by
   ext u;rw[ef,me];simp only[uv,mb,id_eq];constructor
   ·rintro ⟨U,Y,Z⟩;obtain⟨V,X,rfl⟩:=mm.mp Y;exact⟨V,X,me.mp Z⟩
   ·rintro ⟨V,X,Z⟩;exact⟨σ.finsetCongr V,mm.mpr ⟨V,X,rfl⟩,me.mpr Z⟩
  rw[F,Z,hσ]
 ·intro U Y;obtain⟨A,T,rfl⟩:=mm.mp Y;simpa only[ce,ef,cpp] using J A T
 ·intro i E;rw[filter_map,cpp];simpa only[Function.comp_def,ce,ef,cpp] using I i E
abbrev L74_s13 (v w:Fin n):=(sw v w).finsetCongr.finsetCongr
lemma L74_s14 (K c:nn)(r:pff){v w:Fin n}(U:v∈R)(Q:w∈R)(f:fa n->rr):
  let S:=sh R K c r
  (∑ P∈S,f (L74_s13 v w P))=∑ P∈S,f P:=by
 intro S;let σ:=sw v w
 have X:σ.finsetCongr R=R:=by
  ext u;change u∈R.map σ.toEmbedding ↔ _;rw[me];have W:σ.symm u=sw v w u:=rfl;rw[W,sd];split_ifs<;>grind
 let T:=L74_s13 v w
 have Z (P)(V:P∈S):T P∈S:=L74_s12 V σ X;have Y (P) (_:P∈S):T (T P)=P:=T.symm_apply_apply P;exact sum_nbij' T T Z Z Y Y fun _ _=>rfl
def L74_s15 (D P:fa n):=P.filter fun U=>(ps U∩D).Nonempty
def L74_s16 (D P:fa n):=pwr (#(L74_s15 D P))
lemma L74_s17 (D P:fa n):0<=L74_s16 D P:=by unfold L74_s16 pwr;positivity
lemma L74_s18 {c:nn}(Z:P∈sh R K c r)(v w:Fin n)(D:fa n):L74_s16 D P<=4*L74_s16 D (L74_s13 v w P):=by
 let A (t:Fin n):=P.filter fun U=>t∈U;let Q:=L74_s13 v w P
 have X:L74_s15 D P⊆A v∪A w∪L74_s15 D Q:=by
  intro U W;have⟨Y,V⟩:=mf.mp W;simp only[A,L74_s15,mu,mf,Y,V,true_and,and_true];by_cases T:v∈U
  ·exact Or.inl (Or.inl T)
  by_cases O:w∈U
  ·exact Or.inl (Or.inr O)
  refine Or.inr (mm.mpr ⟨U,Y,?_⟩);ext u;change u∈U.map (sw v w).toEmbedding ↔ _;rw[me];change sw v w u∈U ↔ _;rw[sd];split_ifs<;>grind
 have N:=(cu (A v) (A w)).trans (Nat.add_le_add (L74_s11 Z v).1 (L74_s11 Z w).1);unfold L74_s16 pwr;rw[show (4:rr)=2^2 by norm_num,←pow_add];exact por (by norm_num) (((cc X).trans (cu _ _)).trans (Nat.add_le_add N lr))
lemma L74_s19 {α β:Type} [DecidableEq β] (s:Finset α)(f:α->Finset β)(x:rr)(Z:∀ i∈s,(#(f i):rr)<=x):(#(s.biUnion f):rr)<=(#s:rr)*x:=by
 refine (cl.mpr card_biUnion_le).trans ?_;rw[Nat.cast_sum];simpa only[sc,nsm] using sl Z
lemma L74_s20 (u:ba n b k y H M K r)(v:Fin n):(#((ii H).filter fun e=>v∈e):rr)<=pn n (max 0 y+1/10000):=by
 refine ltz (loe ?_) (u.hg.1.1 v);unfold num;congr 2;ext;simp
lemma L74_s21 (u:ba n b k y H M K r)(v:Fin n):(#(uv ((ii H).filter fun e=>v∈e)):rr)<=pn n (max 0 y+1/10000)*2:=by
 let S:=(ii H).filter fun e=>v∈e
 refine ltz (L74_s19 S id 2 ?_) (mr (L74_s20 u v) (by norm_num));intro e Z;simp[L74_s10 H (mf.mp Z).1]
open OMA.S_erdos_1156 renaming L74_s10->it,L74_s13->tw,L74_s15->bz,L74_s16->fw,L74_s17->fnn,L74_s19->uc,L74_s5->bb,L74_s7->pp,L74_s11->bs,L74_s14->smv,L74_s20->ig,L74_s21->bg
lemma L74_s22 (R:bl n)(c:nn)(r:pff)(D:(∑ i∈Icc 1 c,r i)=K)(w:(∑ i∈Icc 1 c,i*r i)=#R):(sh R K c r).Nonempty:=by
 let I:=Icc 1 c
 induction K generalizing r R with
 | zero=>
  have G (i:nn)(Z:i∈I):r i=0:=ez ((ssu (f:=r) (fun _ _=>Nat.zero_le _) Z).trans D.le);have o:R=∅:=card_eq_zero.mp (w.symm.trans (sz fun i Z=>by rw[G i Z,mz]));refine⟨∅,?_⟩;simp[sp,uv,o,disj];grind
 | succ K ih=>
  have⟨i,Z,u⟩:=exists_ne_zero_of_sum_ne_zero (show (∑ i∈I,r i)≠0 by rw[D];simp);let s:pff:=fun j=>if i=j then r j-1 else r j
  have T (j:nn):r j=s j+if i=j then 1 else 0:=by
   unfold s;split<;>grind
  have l:(∑ j∈I,s j)+1=K+1:=by
   have X:=sg (s₁:=I) rfl (fun j _=>T j);rw[sa,sum_ite_eq,ip Z] at X;exact X.symm.trans D
  have g:(∑ j∈I,j*s j)+i=#R:=by
   have X:=sg (s₁:=I) rfl (fun j _=>
    show j*r j=j*s j+if i=j then j else 0 by rw[T,mul_add];split<;>simp)
   rw[sa,sum_ite_eq,ip Z] at X;exact X.symm.trans w
  have⟨U,e⟩:=pc.mp (show 0<#(R.powersetCard i) by
   rw[cp];exact nc (by omega))
  have⟨X,C⟩:=mpc.mp e
  have⟨P,t⟩:=ih (R\U) s (Nat.succ.inj l) (by
   rw[cs X,C,←g,Nat.add_sub_cancel])
  rw[sp] at t;have⟨⟨hd,q,B,hw⟩,hf⟩:=t
  have Q (V)(E:V∈P):Disjoint U V:=by
   refine dl.mpr ?_;intro a ha z;have F:a∈uv P:=mb.mpr ⟨V,E,z⟩;rw[q] at F;exact (ms.mp F).2 ha
  have x:=mem_Icc.mp Z
  have p:U∉P:=by
   intro hh;have⟨v,E⟩:=pc.mp (show 0<#U by omega);exact dl.mp (Q U hh) E E
  refine⟨insert U P,?_⟩;rw[sp];refine⟨⟨?_,?_,by rw[cnm p,B],?_⟩,?_⟩
  ·intro V O W T Y;rcases mti.mp O with rfl|A<;>rcases mti.mp T with rfl|B
   ·exact (Y rfl).elim
   ·exact Q W B
   ·exact (Q V A).symm
   exact hd A B Y
  ·change (insert U P).biUnion id=_;rw[biUnion_insert,id_eq,union_comm];exact (congrArg (fun V:bl n=>V∪U) q).trans (su X)
  ·intro V O;simp only[mti] at O;grind
  intro j hj;rw[T j,filter_insert];have Y:U∉P.filter fun V=>#V=j:=fun h=>p (mf.mp h).1;simp only[C];split<;>simp[Y,hf j hj]
lemma L74_s23 {c:nn}(N:P∈sh R K c r):(#(ii P):rr)=ei c r∧ii P⊆ps R:=by
 rw[sp] at N;have⟨⟨I,G,w,F⟩,E⟩:=N;constructor
 ·have W (U) (Z:U∈P):#U∈Icc 1 c:=mem_Icc.mpr (F U Z)
  have Y:(P:Set (bl n)).PairwiseDisjoint ps:=by
   intro U Z V T Q;apply dl.mpr;intro e X O;have D:=mpc.mp X;have⟨x,J⟩:=pc.mp (show 0<#e by omega);exact dl.mp (I Z T Q) (D.1 J) ((mpc.mp O).1 J)
  rw[ii,card_biUnion Y,Nat.cast_sum,←sum_fiberwise_of_maps_to W];apply sg rfl;intro i W;rw[←E i W,←nsm,←sc];apply sg rfl;intro U Z;rw[ps,cp,(mf.mp Z).2,d]
 intro e X;have⟨V,T,X⟩:=mb.mp X;have⟨C,B⟩:=mpc.mp X;rw[←G];exact mpc.mpr ⟨fun v z=>mb.mpr ⟨V,T,C z⟩,B⟩
lemma L74_s24 (H:fa n)(U:bl n)(t:nn)(R:1<=#(ps U∩ii H))(Q:2*t<=#(ps U∩ii H)):∃ v∈U,(∃ e∈ps U∩ii H,v∈e)∧t<=#((ps U∩ii H).filter fun e=>v∉e):=by
 let F:=ps U∩ii H
 have⟨e,Y⟩:=pc.mp (show 0<#F from R);have⟨W,h⟩:=mpc.mp (mi.mp Y).1;obtain⟨v,w,X,rfl⟩:=ct.mp h;let A (v:Fin n):=F.filter fun e=>v∉e;by_cases P:t<=#(A v)
 ·exact⟨v,W (by simp),⟨_,Y,by simp⟩,P⟩
 refine⟨w,W (by simp),⟨_,Y,by simp⟩,?_⟩
 have Z:F⊆insert ({v,w}:bl n) (A v∪A w):=by
  intro f V;by_cases T:({v,w}:bl n)⊆f
  ·have eq:=es T (by simp[X,it H (mi.mp V).2]);simp[eq]
  simp[A,V] at T ⊢;grind
 have O:=(cc Z).trans (card_insert_le _ _);have N:=cu (A v) (A w);change 2*t<=#F at Q;change t<=#(A w);omega
lemma L74_s25 (K c:nn)(r:pff)(g:fa n->bl n->Fin n->Fin n->rr):
  let S:=sh R K c r
  (∑ P∈S,∑ U∈P,∑ v∈R,∑ w∈R,g (tw v w P) ((sw v w).finsetCongr U) v w)=∑ P∈S,∑ U∈P,∑ v∈R,∑ w∈R,g P U v w:=by
 intro S
 simp_rw[←sum_product' (s:=R)]
 conv_lhs=>rw[sum_sigma',sm]
 conv_rhs=>rw[sum_sigma',sm]
 apply sg rfl;rintro ⟨v,w⟩ h;have⟨X,W⟩:=mem_product.mp h
 rw[sum_sigma,sum_sigma];refine Eq.trans ?_ (smv K c r X W (fun P=>∑ U∈P,g P U v w));apply sg rfl;intro P _
 rw[show tw v w P=P.map (sw v w).finsetCongr.toEmbedding from rfl,sum_map];rfl
lemma L74_s26 (u:ba n b k y H M K r)(c:#R=M)(D:fa n)(s t:nn)(a:1<=s)(ht:2*t<=s):
  let f:=fw D;let B:=fun (i:nn) (U:bl n)=>if i<=#(ps U∩ii H) then (1:rr) else 0;let S:=sh R K (b-1) r
  (M:rr)*(∑ P∈S,f P*∑ U∈P,B s U)<=4*(b:rr)*(pn n (max 0 y+1/10000)*2)*b*(∑ P∈S,f P*∑ U∈P,B t U):=by
 intro f B S;let N:=fun v:Fin n=>uv ((ii H).filter fun e=>v∈e);let g:=fun (U:bl n) (v w:Fin n)=>if v∈U.biUnion N then (if w∈U then B t U else 0) else 0
 have J (U v w):0<=g U v w:=by
  unfold g B;split_ifs<;>norm_num
 have hl (P)(Z:P∈S) (U) (I:U∈P):(M:rr)*B s U<=∑ v∈R,∑ w∈R,g ((sw v w).finsetCongr U) v w:=by
  by_cases Y:s<=#(ps U∩ii H)
  ·have⟨v,l,⟨e,he,G⟩,F⟩:=L74_s24 H U t (a.trans Y) (ht.trans Y);simp only[S,sp] at Z
   have E:v∈R:=by
    rw[←Z.1.2.1];exact mb.mpr ⟨U,I,l⟩
   refine ltz ?_ (ssu (fun i _=>sn (fun w _=>J _ i w)) E);rw[←c,←nsm,←sc];apply sl;intro w _;let V:=(sw v w).finsetCongr U;have j:w∈V:=mm.mpr ⟨v,l,se v w⟩
   have W (x)(X:x∈U) (h:x≠v):x∈V:=by
    by_cases T:x=w
    ·exact T.symm ▸ j
    exact mm.mpr ⟨x,X,swn h T⟩
   have C:t<=#(ps V∩ii H):=by
    refine F.trans (cc ?_);intro f z;simp only[mf,mi,mpc,ps] at z ⊢;have⟨⟨⟨h,g⟩,q⟩,a⟩:=z;exact⟨⟨fun x X=>W x (h X) (by rintro rfl;exact a X),g⟩,q⟩
   have hN:v∈V.biUnion N:=by
    have⟨p,o⟩:=mi.mp he;have⟨Q,O⟩:=mpc.mp p;have⟨x,X,m⟩:=nsu.mp (show ¬ e⊆{v} from fun h=>by simpa[O] using cc h);exact mb.mpr ⟨x,W x (Q X) (by simpa using m),mb.mpr ⟨e,mf.mpr ⟨o,X⟩,G⟩⟩
   change B s U<=g V v w;simp only[g,B,ip hN,ip j,ip Y,ip C,le_refl]
  rw[show B s U=0 from ine Y,mz];exact sn fun _ _=>sn fun _ _=>J _ _ _
 have I (P)(Z:P∈S) (U) (hU:U∈P):(∑ v∈R,∑ w∈R,g U v w)<=b*(pn n (max 0 y+1/10000)*2)*b*B t U:=by
  simp only[S,sp] at Z;have O:=(Z.1.2.2.2 U hU).2.trans (ns _ _);have h0:0<=B t U:=by unfold B;split<;>norm_num
  have eq (v):(∑ w∈R,g U v w)=if v∈U.biUnion N then (∑ w∈R with w∈U,B t U) else 0:=by
   by_cases h:v∈U.biUnion N
   ·simp only[g,ip h,sf]
   simp only[g,ine h,sum_const_zero]
  simp_rw[eq];rw[←sf,sc,nsm,sc,nsm,←ma];refine mr (mmx ?_ ?_ (by positivity) (by unfold pn;positivity)) h0
  ·rw[fm];exact (cl.mpr (cc ir)).trans ((uc U N _ (fun t _=>bg u t)).trans (mr (cl.mpr O) (by unfold pn;positivity)))
  rw[fm];exact cl.mpr ((cc ir).trans O)
 have q (P)(Z:P∈S):(M:rr)*(f P*∑ U∈P,B s U)<=∑ U∈P,∑ v∈R,∑ w∈R,4*f (tw v w P)*g ((sw v w).finsetCongr U) v w:=by
  rw[mul_left_comm,msu];refine (ml (sl (hl P Z)) (fnn D P)).trans ?_;simp_rw[msu]
  exact sl fun U _=>sl fun v _=>sl fun w _=>
   mr (L74_s18 Z v w D) (J _ _ _)
 rw[msu,msu];refine (sl q).trans ?_;rw[L74_s25 K (b-1) r (fun P U v w=>4*f P*g U v w)];apply sl;intro P Z;simp only[←msu];have Y:=sl (I P Z);rw[←msu] at Y;exact (ml Y (mpo (by norm_num:(0:rr)<=4) (fnn D P))).trans (loe (by unfold f;ring))
lemma L74_s27 (Y:cf<=n)(h:de n b y):
  let A:=pn n (1/1000);let J:=pn n (52/100)
  1<=(b:rr)∧100000*(b:rr)^4<=A∧100000<=A∧
  1<=J∧pn n (max 0 y+1/10000)<=J∧
  16*(A*J)^3<=(n:rr)^2∧
  A^6*J^2<=(n:rr)*pn n (5/100)∧
  A^6*pn n (5/100)<=pn n (7/100):=by
 intro A J;have X:=(bn Y).1;have Z:(0:rr)<n:=by linarith
 have V:1<=(b:rr):=by exact_mod_cast (bb Y h).2.2.1
 have U:100000*(b:rr)^4<=A:=by
  have P:=pol (cn (α:=rr) b) (bb Y h).2.1 4;have T:1<=L n:=by linarith[(bn Y).2.1]
  unfold A;linarith[por T (by decide:4<=6),(bn Y).2.2.2,sqn ((L n)^2)]
 have W:100000<=A:=by linarith[olo V (n:=4)]
 have R:1<=J:=one_le_rpow X.le (by norm_num);refine⟨V,U,W,R,re X.le ?_,
?_,?_,?_⟩
 ·have Q:max 0 y<=51/100:=max_le (by norm_num) h.2.2.2;linarith
 ·refine (mr (show 16<=A by linarith) (pnn (mpo (by linarith) (by linarith)) 3)).trans ?_;unfold A J pn;rw[←ra Z,←rm Z.le,←ra Z,←rpow_natCast (n:rr) 2];exact re X.le (by norm_num)
 ·unfold A J pn;rw[←rm Z.le,←rm Z.le,←ra Z,show (n:rr)*(n:rr)^((5:rr)/100)=(n:rr)^((1:rr)+5/100) by rw[ra Z,rpow_one]];exact re X.le (by norm_num)
 unfold A pn;rw[←rm Z.le,←ra Z];exact re X.le (by norm_num)
lemma L74_s28 {V:bl n}(h:#V<=b):(#(ps V):rr)<=(b:rr)^2:=by
 rw[ps,cp];exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h 2)
include hn u hr in
lemma L74_s29:(sh R K (b-1) r).Nonempty∧(K:rr)<=n∧(n:rr)/2<=M∧(n:rr)^2<=16*d M∧0<d M∧0<=ei (b-1) r∧ei (b-1) r<=(n:rr)*b^2:=by
 have N:=L74_s22 R (b-1) r u.prof.1.1 (u.prof.1.2.1.trans hr.symm);have⟨P,Z⟩:=N;have J:=(L74_s23 Z).1
 have W:K<=n:=by
  refine ltz ?_ u.params.2.1;rw[←u.prof.1.1,←u.prof.1.2.1];exact sl fun i I=>by simpa using nmr (r i) (mem_Icc.mp I).1
 have U:(n:rr)/2<=M:=by
  have G:85*(n:rr)<=100*M:=by exact_mod_cast u.params.1
  linarith[cn (α:=rr) n]
 have Y:=(bn hn).2.2.1;have X:0<M:=nz (α:=rr)|>.mp (by linarith);have T:(n:rr)^2<=16*d M:=by nlinarith only[Y,U,L74_s6 M X]
 refine⟨⟨P,Z⟩,cl.mpr W,U,T,by nlinarith only[T,Y],?_⟩;rw[←J];rw[sp] at Z;refine⟨by positivity,ltz (uc P ps ((b:rr)^2) ?_) ?_⟩
 ·intro V F;exact L74_s28 ((Z.1.2.2.2 V F).2.trans (ns _ _))
 rw[Z.1.2.2.1];exact mr (cl.mpr W) (by positivity)
include hn h u hr in
lemma L74_s30 (D:fa n):
  let f:=fw D;let S:=sh R K (b-1) r
  (∑ P∈S,f P)/2<=∑ P∈S,if ok H P then f P else 0:=by
 intro f S;have W (P):0<=f P:=fnn _ _;let A:=pn n (1/1000);let J:=pn n (52/100);let B:=fun (i:nn) (U:bl n)=>if i<=#(ps U∩ii H) then (1:rr) else 0;let X:=fun i=>∑ P∈S,f P*∑ U∈P,B i U;have Q (i U):0<=B i U:=by unfold B;split<;>norm_num
 have O (i):0<=X i:=sn fun P _=>mpo (W P) (sn fun _ _=>Q _ _);have⟨v,N,ha,hj,t,q,_⟩:=L74_s27 hn h;have⟨_,p,o,_⟩:=L74_s29 hn u hr;have Z:(0:rr)<n:=by linarith[(bn hn).1]
 have m:0<=A*J:=by unfold A J pn;positivity
 have I (i j:nn)(l:1<=i) (G:2*j<=i):(n:rr)/2*X i<=A*J*X j:=by
  refine (mr o (O i)).trans ((L74_s26 u hr D i j l G).trans ?_);refine mr ?_ (O j)
  have g:8*(b:rr)^2<=A:=by
   unfold A;linarith[por v (by decide:2<=4),sqn (b:rr)]
  unfold J;linarith[mmx g t (by unfold pn;positivity) (by unfold A pn;positivity)]
 have e:X 0<=(n:rr)*(∑ P∈S,f P):=by
  rw[msu];apply sl;intro P Z;simp only[S,sp] at Z;rw[mc];exact mr (by simpa[B,Z.1.2.2.1] using p) (W P)
 have c:((n:rr)/2)^3*X 5<=(A*J)^3*X 0:=by
  linarith[ml (I 5 2 (by decide) (by decide)) (sqn (n:rr)),ml (I 2 1 (by decide) (by decide)) (mpo Z.le m),ml (I 1 0 (by decide) (by decide)) (sqn (A*J))]
 have x:X 5<=(∑ P∈S,f P)/2:=by
  apply lml _ (by positivity:0<((n:rr)/2)^3);refine c.trans ?_;have a:16*(A*J)^3<=(n:rr)^2:=q;linarith[mmx a e (O 0) (sqn _)]
 have h4 (P:fa n)(_:P∈S):1<=(∑ U∈P,B 5 U)+(if ok H P then (1:rr) else 0):=by
  by_cases Y:ok H P
  ·rw[ip Y];exact al (sn fun _ _=>Q _ _)
  rw[ine Y,add_zero];unfold ok at Y;push Not at Y;have⟨U,hU,W⟩:=Y;refine ltz ?_ (ssu (fun V _=>Q 5 V) hU);exact loe (ip (by omega:5<=#(ps U∩ii H))).symm
 have w:=sl (s:=S) fun P Z=>ml (h4 P Z) (W P);simp only[mo,mul_add,mul_ite,mz,sa] at w;unfold X at x;linarith
include hn h u hr in
lemma L74_s31 (D:fa n)(v:Fin n):
  let f:=fw D;let S:=sh R K (b-1) r
  (n:rr)/2*(∑ P∈S,if v∈uv (ii H∩ii P) then f P else 0)<=pn n (52/100)*(8*b)*(∑ P∈S,f P):=by
 intro f S;let N:=uv ((ii H).filter fun e=>v∈e);let A (P:fa n):=N.biUnion fun t=>uv (P.filter fun U=>t∈U);let Y (P:fa n):=if v∈uv (ii H∩ii P) then f P else 0;let T:=tw v;have Q (P):0<=f P:=fnn _ _
 have q:(#N:rr)<=pn n (52/100)*2:=(bg u v).trans (mr (L74_s27 hn h).2.2.2.2.1 (by norm_num))
 have p (P)(X:P∈S):(n:rr)/2*Y P<=∑ w∈R,if w∈A (T w P) then 4*f (T w P) else 0:=by
  have J:(n:rr)/2<=#R:=(L74_s29 hn u hr).2.2.1.trans (by rw[hr]);refine (mr J (show 0<=Y P by unfold Y;split;exact Q _;exact lr)).trans ?_
  rw[←nsm,←sc];apply sl;intro w _;unfold Y;split
  next Z=>
   have⟨e,Z,W⟩:=mb.mp Z;have⟨I,Z⟩:=mi.mp Z;have⟨V,o,m⟩:=mb.mp Z;have⟨x,J⟩:=mpc.mp m;have⟨a,O,G⟩:=nsu.mp (show ¬ e⊆{v} from fun h=>by simpa[J] using cc h);have l:a∈N:=mb.mpr ⟨e,mf.mpr ⟨I,W⟩,O⟩;let σ:=sw v w;have j:σ.finsetCongr V∈T w P:=mm.mpr ⟨V,o,rfl⟩
   have F:w∈σ.finsetCongr V:=mm.mpr ⟨v,x W,se _ _⟩
   have E:a∈σ.finsetCongr V:=by
    by_cases h:a=w
    ·rwa[h]
    exact mm.mpr ⟨a,x O,swn (by simpa using G) h⟩
   have i:w∈A (T w P):=mb.mpr ⟨a,l,mb.mpr ⟨_,mf.mpr ⟨j,E⟩,F⟩⟩;rw[ip i];exact L74_s18 X v w D
  split
  ·exact mpo (by norm_num) (Q _)
  exact lr
 have g (P)(X:P∈S):(∑ w∈R,if w∈A P then 4*f P else 0)<=pn n (52/100)*(8*b)*f P:=by
  have O:(#(A P):rr)<=#N*(b:rr):=uc N _ _ fun a _=>cl.mpr ((bs X a).2.trans (ns _ _));rw[←sf,fm,sc,nsm];have I:=((cl.mpr (cc (ir (s₁:=R)))).trans O).trans (mr q (cn _));linarith[mr I (Q P)]
 by_cases W:v∈R
 ·rw[msu,msu];refine (sl p).trans (ltz ?_ (sl g));rw[sm,sm (s:=S)];apply sl;intro w F;exact (smv K (b-1) r W F (fun P=>if w∈A P then 4*f P else 0)).le
 have c (P)(X:P∈S):Y P=0:=by
  apply ine;intro Z;have⟨e,Z,C⟩:=mb.mp Z;exact W ((mpc.mp ((L74_s23 X).2 (mi.mp Z).2)).1 C)
 change _*(∑ P∈S,Y P)<=_;rw[sz c,mz];exact mpo (by unfold pn;positivity) (sn fun _ _=>Q _)
def L74_s32 (H:fa n) (a:Fin n):=uv ((ii H).filter fun e=>a∈e)
def L74_s33 (D:fa n) (e:bl n) (P:fa n):=fw (insert e D) P-fw D P
lemma L74_s34 (D:fa n)(e:bl n)(P:fa n):bz D P⊆bz (insert e D) P:=by
 intro V Y;have⟨X,f,Z⟩:=mf.mp Y;exact mf.mpr ⟨X,f,mi.mpr ⟨(mi.mp Z).1,mti.mpr (Or.inr (mi.mp Z).2)⟩⟩
lemma L74_s35 (D:fa n) (e:bl n) (P:fa n):0<=L74_s33 D e P:=sub_nonneg.mpr (por (by norm_num:(1:rr)<=2) (cc (L74_s34 D e P)))
open OMA.S_erdos_1156 renaming L74_s27->bd,L74_s29->br,L74_s32->ng,L74_s33->df,L74_s23->fs
lemma L74_s36 {D P:fa n}(C:D⊆ii H){a v x z:Fin n}(w:a≠v)(u:x≠z)(s:({a,v}:bl n)∈ii H)(q:({a,v}:bl n)∉D)(ha:a∉uv (ii H∩ii P))(hv:v∉uv (ii H∩ii P)){V:bl n}(hV:V∈P)(hx:x∈V)(p:z∈V)(o:∀ t∈V,t∉uv (ii H∩ii P)∪(ng H a∪ng H v)):
  let Q:=tw v z (tw a x P)
  fw D P<=df D {a,v} Q:=by
 intro Q;let E:bl n:={a,v};let A:=sw a x;let B:=sw v z;let S (U:bl n):=B.finsetCongr (A.finsetCongr U);have hm (U) (X:U∈P):S U∈Q:=mm.mpr ⟨_,mm.mpr ⟨U,X,rfl⟩,rfl⟩;have T {U f}(X:U∈P) (Z:f∈ps U) (Y:f∈ii H){t}(T:t∈f):t∈uv (ii H∩ii P):=mb.mpr ⟨_,mi.mpr ⟨Y,mb.mpr ⟨U,X,Z⟩⟩,T⟩
 have m:fw D P<=fw D Q:=by
  apply por (by norm_num:(1:rr)<=2);refine ci S ?_ (B.finsetCongr.injective.comp A.finsetCongr.injective).injOn;intro U X;have⟨X,f,Z⟩:=mf.mp X;have⟨Z,R⟩:=mi.mp Z;have⟨l,G⟩:=mpc.mp Z;refine mf.mpr ⟨hm U X,f,mi.mpr ⟨mpc.mpr ⟨?_,G⟩,R⟩⟩
  intro t h;have F:=T X Z (C R) h;have O (i) (W:i∈V):t≠i:=by rintro rfl;exact o _ W (mem_union_left _ F)
  exact mm.mpr ⟨t,mm.mpr ⟨t,l h,swn (by grind) (O x hx)⟩,swn (by grind) (O z p)⟩
 have O (i)(W:i∈V) (f) (Z:f∈ii H) (N:i∈f):a∉f∧v∉f:=by
  have h:=o i W;simp only[mu,not_or,ng,uv,mb,mf,id_eq] at h;exact⟨fun g=>h.2.1 ⟨f,⟨Z,g⟩,N⟩,fun g=>h.2.2 ⟨f,⟨Z,g⟩,N⟩⟩
 have J:a≠z:=by rintro rfl;exact (O _ p E s (by simp[E])).1 (by simp[E])
 have hE:E∈ps (S V):=by
  have m:a∈S V:=mm.mpr ⟨a,mm.mpr ⟨x,hx,sr _ _⟩,swn w J⟩;have h2:v∈S V:=mm.mpr ⟨z,mm.mpr ⟨z,p,swn J.symm u.symm⟩,sr _ _⟩;exact mpc.mpr ⟨by intro i W;simp[E] at W;grind,it H s⟩
 have h2:S V∉bz D Q:=by
  intro h;have⟨_,f,Z⟩:=mf.mp h;have⟨Z,Y⟩:=mi.mp Z;have⟨l,G⟩:=mpc.mp Z
  have F (t)(T:t∈f):t∈V∨t=a∨t=v:=by
   have h:sw a x (sw v z t)∈V:=me.mp (me.mp (l T));simp only[sd] at h;split_ifs at h<;>grind
  by_cases e:f⊆V
  ·have⟨t,I⟩:=pc.mp (show 0<#f by omega);exact o t (e I) (mem_union_left _ (T hV (mpc.mpr ⟨e,G⟩) (C Y) I))
  have⟨i,W,hiv⟩:=nsu.mp e
  have c:f⊆E:=by
   intro j hj;rcases F j hj with h|h|h
   ·have:=O _ h f (C Y) hj
    have:=F i W
    grind
   all_goals simp[E,h]
  have heq:f=({a,v}:bl n):=es c ((it H s).le.trans G.ge);exact q (heq ▸ Y)
 have h3:insert (S V) (bz D Q)⊆bz (insert E D) Q:=insert_subset_iff.mpr ⟨mf.mpr ⟨hm V hV,E,mi.mpr ⟨hE,mem_insert_self _ _⟩⟩,L74_s34 _ _ _⟩;have h4:=por (by norm_num:(1:rr)<=2) (cc h3);rw[cnm h2,pow_succ] at h4;unfold df fw pwr
 unfold fw pwr at m;unfold E at h4;linarith
lemma L74_s37 (P:fa n)(Z:P∈sh R K (b-1) r)(X:bl n):ei (b-1) r<=(#(ii (P.filter fun U=>U⊆X)):rr)+(#(R\X):rr)*(b:rr)^2:=by
 let C:=P.filter fun U=>U⊆X;let F (t:Fin n):=ii (P.filter fun U=>t∈U)
 have N:=(fs Z).1;have W (t:Fin n):=(bs Z t).1;rw[sp] at Z
 have J:ii P⊆ii C∪(R\X).biUnion F:=by
  intro e V;have⟨U,Q,V⟩:=mb.mp V;by_cases T:U⊆X
  ·exact mu.mpr (Or.inl (mb.mpr ⟨U,mf.mpr ⟨Q,T⟩,V⟩))
  have⟨t,W,O⟩:=nsu.mp T
  have I:t∈R:=by
   rw[←Z.1.2.1];exact mb.mpr ⟨U,Q,W⟩
  exact mu.mpr (Or.inr (mb.mpr ⟨t,ms.mpr ⟨I,O⟩,mb.mpr ⟨U,mf.mpr ⟨Q,W⟩,V⟩⟩))
 have G (t:Fin n):(#(F t):rr)<=(b:rr)^2:=by
  refine (uc (P.filter fun U=>t∈U) ps ((b:rr)^2) ?_).trans ?_
  ·intro U T;exact L74_s28 ((Z.1.2.2.2 U (mf.mp T).1).2.trans (ns _ _))
  simpa only[no,om] using mr (cl (α:=rr)|>.mpr (W t)) (sqn (b:rr))
 rw[←N];have Y:=cl (α:=rr)|>.mpr ((cc J).trans (cu _ _));rw[na] at Y;exact Y.trans (aa lr (uc (R\X) F _ fun t _=>G t))
include hn h u in
lemma L74_s38 (a v:Fin n)(V:P∈sh R K (b-1) r):
  let T:=uv (ii H∩ii P);let X:=R\(T∪(ng H a∪ng H v))
  ei (b-1) r<=(#(ii (P.filter fun U=>U⊆X)):rr)+(10*b*pn n (52/100)+(#T:rr))*(b:rr)^2:=by
 intro T X;refine (L74_s37 P V X).trans (aa lr (mr ?_ (by positivity)));have Y (A B:bl n):(#(A∪B):rr)<=(#A:rr)+#B:=by exact_mod_cast cu A B
 have Q:(#(R\X):rr)<=(#(T∪(ng H a∪ng H v)):rr):=cl.mpr (cc (by intro i O;simp[X] at O;grind));have W (i):(#(ng H i):rr)<=pn n (52/100)*2:=(bg u i).trans (mr (bd hn h).2.2.2.2.1 (by norm_num))
 linarith[Y T (ng H a∪ng H v),Y (ng H a) (ng H v),W a,W v,mr (bd hn h).1 (show 0<=pn n (52/100) by unfold pn;positivity),show 0<=pn n (52/100) by unfold pn;positivity]
lemma L74_s39 (w:D⊆ii H){a v:Fin n}(W:a≠v)(u:a∈R)(t:v∈R)(s:({a,v}:bl n)∈ii H)(Q:({a,v}:bl n)∉D){F:bl n}(Y:F∈ps R):
  let T (P:fa n):=uv (ii H∩ii P);let X (P:fa n):=R\(T P∪(ng H a∪ng H v));let B (P:fa n):=ii (P.filter fun U=>U⊆X P);let f:=fw D;let S:=sh R K (b-1) r
  (∑ P∈S,if F∈B P∧a∉T P∧v∉T P then f P else 0)<=∑ P∈S,df D {a,v} P:=by
 intro T X B f S;have⟨Z,p⟩:=mpc.mp Y;obtain⟨x,z,O,rfl⟩:=ct.mp p;have N:x∈R:=Z (by simp);have J:z∈R:=Z (by simp);let q (P:fa n):=df D {a,v} P;let A:=tw a x;let L:=tw v z
 have eq:(∑ P∈S,q (L (A P)))=∑ P∈S,q P:=(smv K (b-1) r u N (fun P=>q (L P))).trans (smv K (b-1) r t J q);refine ltz ?_ eq.le;apply sl;intro P j;split
 next o=>
  have⟨m,I,G⟩:=o;have⟨V,E,Y⟩:=mb.mp m;have⟨E,C⟩:=mf.mp E;exact L74_s36 w W O s Q I G E ((mpc.mp Y).1 (by simp)) ((mpc.mp Y).1 (by simp)) (fun _ l=>(ms.mp (C l)).2)
 exact L74_s35 _ _ _
set_option maxHeartbeats 500000 in
include hn h u hr in
lemma L74_s40 (hd:D⊆ii H){e:bl n}(Z:e∈ps R∩ii H)(t:e∉D):
  let f:=fw D;let S:=sh R K (b-1) r
  (ei (b-1) r-pn n (1/1000)*pn n (52/100))*(∑ P∈S,f P)<=d M*(∑ P∈S,df D e P):=by
 intro f S;have⟨Z,q⟩:=mi.mp Z;have⟨E,I⟩:=mpc.mp Z;obtain⟨a,v,p,rfl⟩:=ct.mp I;have ha:a∈R:=E (by simp);have hv:v∈R:=E (by simp);let T (P:fa n):=uv (ii H∩ii P);let X (P:fa n):=R\(T P∪(ng H a∪ng H v));let B (P:fa n):=ii (P.filter fun U=>U⊆X P)
 let Y (F:bl n)(P:fa n):=if F∈B P∧a∉T P∧v∉T P then f P else 0;let z:=∑ P∈S,f P;let Ye:=∑ P∈S,df D {a,v} P;let C (i:Fin n) (P:fa n):=if i∈T P then f P else 0;let F:=ei (b-1) r;let J:=pn n (52/100);let A:=pn n (1/1000)
 have o (P):0<=f P:=fnn _ _;have hz:0<=z:=sn fun _ _=>o _;have hy (W) (hw:W∈ps R):(∑ P∈S,Y W P)<=Ye:=L74_s39 hd p ha hv q t hw;have Q:=sl hy;rw[sm,sc,nsm,ps,cp,hr] at Q;change (∑ P∈S,∑ W∈ps R,Y W P)<=d M*Ye at Q;have hF:0<=F:=sn fun _ _=>by unfold d;positivity
 have hj:0<=J:=by unfold J pn;positivity
 have I (i):(n:rr)/2*(∑ P∈S,C i P)<=J*(8*b)*z:=L74_s31 hn h u hr D i
 have h1 (P)(c:P∈S):F*f P<=(∑ W∈ps R,Y W P)+10*b^3*J*f P+b^2*(f P*(#(T P):rr))+F*(C a P+C v P):=by
  have hq:=o P;have h4:0<=∑ W∈ps R,Y W P:=sn fun W _=>by unfold Y;split<;>positivity
  by_cases V:a∈T P
  ·rw[show C a P=f P from ip V,mul_add F];have:0<=C v P:=by unfold C;split<;>positivity
   exact le_add_of_nonneg_of_le (by positivity) (ar (by positivity))
  by_cases O:v∈T P
  ·rw[show C a P=0 from ine V,show C v P=f P from ip O,zero_add];exact al (by positivity)
  have x:B P⊆ps R:=by
   intro e Z;have⟨U,hU,Z⟩:=mb.mp Z;exact (fs c).2 (mb.mpr ⟨U,(mf.mp hU).1,Z⟩)
  have m:(∑ W∈ps R,Y W P)=(#(B P):rr)*f P:=by
   simp only[Y,V,O,not_false_eq_true,and_true];rw[←sf,fm,inter_eq_right.mpr x,sc,nsm]
  rw[m,show C a P=0 from ine V,show C v P=0 from ine O];have hs:F<=(#(B P):rr)+(10*b*J+(#(T P):rr))*(b:rr)^2:=L74_s38 hn h u a v c;linarith[mr hs hq]
 have G:=sl h1;simp only[sa,←msu] at G
 have hi:(∑ P∈S,f P*(#(T P):rr))<=16*b*J*z:=by
  have Z (P):f P*(#(T P):rr)=∑ i:Fin n,C i P:=by
   unfold C;rw[←sf,fm,univ_inter,sc,nsm,mc]
  have G:=sl (s:=univ) fun i _=>I i;rw[←msu,sc,nsm,card_univ,Fintype.card_fin,sm] at G;simp_rw[Z];apply lml _ (show (0:rr)<n by linarith[(bn hn).1]);linarith
 have h2 (i):F*(∑ P∈S,C i P)<=16*(b:rr)^3*J*z:=by
  have I:=I i;have l:0<=∑ P∈S,C i P:=sn fun P _=>by unfold C;split<;>first | exact o _ | exact lr
  have j:F<=(n:rr)*b^2:=(br hn u hr).2.2.2.2.2.2;linarith[mr j l,ml I (sqn (b:rr))]
 have hb:=(bd hn h).1
 have g:58*(b:rr)^3<=A:=by
  unfold A;linarith[(bd hn h).2.1,por hb (by decide:3<=4),olo hb (n:=3)]
 change (F-A*J)*z<=d M*Ye;linarith[ml hi (sqn (b:rr)),h2 a,h2 v,mr g (mpo hj hz)]
lemma L74_s41 {F L N z w:rr}(Y:0<N)(J:0<=L)(U:0<=z)(R:0<=w)(Q:(F-L)*z<=N*w):exp ((F-L)/N-(F/N)^2)*z<=z+w:=by
 by_cases h:F<=L
 ·have X:(F-L)/N-(F/N)^2<=0:=by
   linarith[div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) Y.le,sqn (F/N)]
  exact (mul_le_of_le_one_left U (exp_le_one_iff.mpr X)).trans (ar R)
 let p:=(F-L)/N
 have T:0<=p:=dn (by linarith) Y.le;have W:p<=F/N:=dlr (by linarith) Y.le;have V:0<1+p:=by linarith
 have Z:=lp (inv_pos.mpr V);rw[log_inv] at Z
 have X:p-p^2<=1-(1+p)⁻¹:=by
  rw[le_sub_comm,inv_eq_one_div,dle V];nlinarith[pnn T 3]
 have P:exp (p-(F/N)^2)<=1+p:=by
  rw[←llp V];linarith[pol T W 2]
 have O:p*z<=w:=by
  unfold p;rw[div_mul_eq_mul_div,dle Y,mc w];exact Q
 apply (mr P U).trans;linarith
include hn h u hr in
lemma L74_s42 (D:fa n)(V:D⊆ps R∩ii H):
  let S:=sh R K (b-1) r;let F:=ei (b-1) r;let C:=(F-pn n (1/1000)*pn n (52/100))/d M-(F/d M)^2
  exp (#D*C)*#S<=∑ P∈S,fw D P:=by
 intro S F C
 induction D using Finset.induction_on with
 | empty=>
  simp[fw,bz,pwr]
 | @insert e D U ih=>
  have T:D⊆ps R∩ii H:=fun _ h=>V (mti.mpr (Or.inr h));have Z:D⊆ii H:=Subset.trans T ir;have Y:=V (mti.mpr (Or.inl rfl));let f:=fw D;let w:=df D e
  have Q:exp C*(∑ P∈S,f P)<=(∑ P∈S,f P)+∑ P∈S,w P:=by
   have⟨_,_,_,_,O,N,_⟩:=br hn u hr;exact L74_s41 O (by unfold pn;positivity) (sn (fun _ _=>fnn _ _)) (sn (fun _ _=>L74_s35 _ _ _)) (L74_s40 hn h u hr Z Y U)
  rw[cnm U,na,no,add_mul,om,add_comm,exp_add,ma];refine (ml (ih T) (ep _).le).trans (Q.trans ?_);simp only[f,w,df,sum_sub_distrib];linarith
include hn h u in
lemma L74_s43:
  let J:=pn n (52/100)
  (n:rr)*th n b<=J∧(#(ii H):rr)<=n*J:=by
 intro J;have⟨R,P,_,C,_⟩:=bd hn h;have⟨_,O,X,_⟩:=pp hn h;have N:=(bn hn).1;have Y:(0:rr)<n:=by linarith
 have W:=(bn hn).2.2.1;have V:0<=J:=by unfold J pn;positivity
 constructor
 ·have U:(n:rr)^2<=4*d n:=by
   nlinarith only[W,L74_s6 n (nz (α:=rr)|>.mp Y)]
  have T:4*d b<=pn n (1/1000):=by
   linarith[L74_s6 b (bb hn h).2.2.1,P,R,por R (by decide:2<=4),sqn (b:rr)]
  have I:pn n (1/1000)*nu n b<=(n:rr)*J:=by
   rw[h.2.1];unfold J pn;rw[←ra Y,show (n:rr)*(n:rr)^((52:rr)/100)=(n:rr)^((1:rr)+52/100) by rw[ra Y,rpow_one]];exact re N.le (by linarith[h.2.2.2])
  have G:=(mr T X.le).trans I;unfold th;rw[←md,dle O];linarith[ml G Y.le,mr U V]
 let F (v:Fin n):=(ii H).filter fun e=>v∈e
 have E:ii H⊆univ.biUnion F:=by
  intro e Q;have⟨v,D⟩:=pc.mp (show 0<#e by rw[it H Q];decide);exact mb.mpr ⟨v,mem_univ _,mf.mpr ⟨Q,D⟩⟩
 refine (cl.mpr (cc E)).trans ?_;simpa using uc univ F J (fun i _=>(ig u i).trans (bd hn h).2.2.2.2.1)
lemma L74_s44 (W:cf<=n)(h:de n b y)(i:nn)(O:i<=3):
  let C (i:nn):=((n-i).choose (b-i):rr)
  (n:rr)*C (i+1)<=2*b*C i:=by
 intro C;have Z:=(bn W).2.2.1;have Y:=(bb W h).1;have T:6<=n:=by exact_mod_cast Z
 have R:6<=b:=by exact_mod_cast Y
 have V:=cm (n:=n-i) (k:=b-i) (s:=1) (by omega);rw[co,co,Nat.sub_sub,Nat.sub_sub] at V;have X:C i*((b-i:nn):rr)=((n-i:nn):rr)*C (i+1):=by unfold C;exact_mod_cast V
 have Q:(n:rr)<=2*((n-i:nn):rr):=by exact_mod_cast (show n<=2*(n-i) by omega)
 have P:((b-i:nn):rr)<=b:=cl.mpr (ns _ _);have U (j):0<=C j:=cn _;linarith[mr Q (U (i+1)),mr P (U i)]
include hn h u in
lemma L74_s45 {e:bl n}(I:#e=2)(G:e∉ii H)(B:fa n)(v:∀ U∈B,#U=b∧e⊆U∧(ps U∩ii H).Nonempty):
  let J:=pn n (52/100);let C (i:nn):=((n-i).choose (b-i):rr)
  (#B:rr)<=2*J*C 3+n*J*C 4:=by
 intro J C;let N (x:Fin n):=(ii H).filter fun f=>x∈f;let W:=e.biUnion N;let V (i:nn) (f:bl n):=B.filter fun U=>e∪f⊆U∧#(e∪f)=i
 have o:(#W:rr)<=2*J:=by
  have m (x:Fin n)(_:x∈e):(#(N x):rr)<=J:=by
   exact (ig u x).trans (bd hn h).2.2.2.2.1
  simpa only[W,I,Nat.cast_ofNat] using uc e N J m
 have t (i:nn)(f:bl n):(#(V i f):rr)<=C i:=by
  by_cases h:(V i f).Nonempty
  ·have⟨U,Y⟩:=h;apply cl.mpr;apply L74_s8 (mf.mp Y).2.2;intro T l;have⟨X,s⟩:=mf.mp l;exact⟨(v T X).1,s.1⟩
  unfold C;rw[not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero];positivity
 have R:B⊆W.biUnion (V 3)∪(ii H).biUnion (V 4):=by
  intro U Y;have⟨_,j,⟨f,F⟩⟩:=v U Y;have⟨F,Z⟩:=mi.mp F;have⟨E,Q⟩:=mpc.mp F;have q:e∪f⊆U:=union_subset j E;by_cases O:Disjoint e f
  ·have D:#(e∪f)=4:=by rw[card_union_of_disjoint O,I,Q]
   exact mu.mpr (Or.inr (mb.mpr ⟨f,Z,mf.mpr ⟨Y,q,D⟩⟩))
  rw[dl] at O;push Not at O;have⟨x,p,P⟩:=O;have z:f∈W:=mb.mpr ⟨x,p,mf.mpr ⟨Z,P⟩⟩;have X:0<#(e∩f):=pc.mpr ⟨x,mi.mpr ⟨p,P⟩⟩;have s:#(e∩f)<#e:=card_lt_card ⟨inter_subset_left,fun h=>G ((es (Subset.trans h ir) (Q.le.trans I.ge)).symm ▸ Z)⟩
  have D:#(e∪f)=3:=by
   have g:=card_union_add_card_inter e f;omega
  exact mu.mpr (Or.inl (mb.mpr ⟨f,z,mf.mpr ⟨Y,q,D⟩⟩))
 have X:=cl (α:=rr)|>.mpr ((cc R).trans (cu _ _));rw[na] at X;exact X.trans (aa ((uc W (V 3) (C 3) fun f _=>t 3 f).trans (mr o (cn _))) ((uc (ii H) (V 4) (C 4) fun f _=>t 4 f).trans (mr (L74_s43 hn h u).2 (cn _))))
include hn h u in
lemma L74_s46 {e:bl n}(F:#e=2)(V:e∉ii H):
  let J:=pn n (52/100)
  (n:rr)*(lc b H e-th n b)<=(4*b+4*(b:rr)^2)*J*th n b:=by
 intro J;let A:=(ordinary b H).filter fun U=>e∈free H U;let B:=A.filter fun U=>(ps U∩ii H).Nonempty;let C (i:nn):=((n-i).choose (b-i):rr);let P:=pwr (b.choose 2);have z:0<P:=by unfold P pwr;positivity
 have Y (U:bl n)(Z:U∈A):#U=b∧e⊆U∧#(ps U∩ii H)<=1:=by
  have⟨x,T⟩:=mf.mp Z;have⟨Y,w⟩:=ms.mp x;have E:=(mpc.mp (ms.mp Y).1).2;have R:=(mpc.mp (ms.mp T).1).1
  exact⟨E,R,by
   by_contra! v;exact w (mf.mpr ⟨Y,v⟩)⟩
 have t:(#A:rr)<=C 2:=cl.mpr (L74_s8 F b A (fun U Z=>⟨(Y U Z).1,(Y U Z).2.1⟩))
 have s:(#B:rr)<=2*J*C 3+n*J*C 4:=by
  apply L74_s45 hn h u F V;intro U Z;have⟨Z,Q⟩:=mf.mp Z;exact⟨(Y U Z).1,(Y U Z).2.1,Q⟩
 have R (U:bl n)(Z:U∈A):fair (free H U)*P<=1+(if (ps U∩ii H).Nonempty then (1:rr) else 0):=by
  have O:=card_sdiff_add_card_inter (ps U) (ii H);have D:=(Y U Z).2.2;have E:#(ps U)=b.choose 2:=by rw[ps,cp,(Y U Z).1]
  unfold fair P pwr;rw[one_div,inv_mul_le_iff₀ (by positivity)];split
  ·rw[show (1:rr)+1=2 by norm_num,←pow_succ];exact por (by norm_num) (by unfold free;omega)
  next q=>
   rw[not_nonempty_iff_eq_empty.mp q,card_empty] at O;rw[add_zero,mo,show b.choose 2=#(free H U) by unfold free;omega]
 have N:=sl R;rw[←sum_mul,sa,←sf,sc,sc,nsm,nsm,mo,mo] at N;change lc b H e*P<=(#A:rr)+#B at N;have⟨Q,o,_⟩:=pp hn h
 have I:C 2*d n=(n.choose b:rr)*d b:=by unfold C d;rw[mc];exact_mod_cast (cm (n:=n) Q).symm
 have G:nu n b=(n.choose b:rr)/P:=by
  unfold nu d P pwr;rw[rpow_neg (by norm_num:(0:rr)<=2),rpow_natCast,div_eq_mul_inv]
 have X:th n b*P=C 2:=by
  unfold th;rw[G];field_simp;linarith
 have O:(n:rr)*C 3<=2*b*C 2:=L74_s44 hn h 2 (by decide);have D:(n:rr)*C 4<=2*b*C 3:=L74_s44 hn h 3 (by decide);have m:0<=J:=by unfold J pn;positivity
 apply le_of_mul_le_mul_right _ z;rw[ma,sub_mul,ma _ (th n b),X];have p:=N.trans (aa t s);linarith[ml p (cn (α:=rr) n),ml D (show 0<=(n:rr)*J by positivity),ml O (show 0<=(2+2*(b:rr))*J by positivity)]
include hn h u in
lemma L74_s47 {e:bl n}(T:#e=2)(X:e∉ii H):
  let J:=pn n (52/100)
  py b H e<=th n b+pn n (1/1000)*J^2/(n:rr)^2:=by
 intro J;have W:(0:rr)<n:=by linarith[(bn hn).1]
 have F:0<=J:=by unfold J pn;positivity
 have⟨R,_,_,V⟩:=pp hn h
 have Q:1<=d b:=by
  unfold d;exact_mod_cast nc R
 have U:(n:rr)*th n b<=J:=(L74_s43 hn h u).1
 have P:py b H e<=lc b H e+(th n b)^2/2:=by
  unfold py;have O:0<=lc b H e:=sn fun _ _=>by unfold fair pwr;positivity
  linarith[mpo (mpo O (sub_nonneg.mpr Q)) V]
 have N:(n:rr)*(lc b H e-th n b)<=(4*b+4*(b:rr)^2)*J*th n b:=L74_s46 hn h u T X
 have I:(4*b+4*(b:rr)^2)+1<=pn n (1/1000):=by
  have⟨Z,G,_⟩:=bd hn h;linarith[por Z (by decide:2<=4),por Z (by decide:1<=4),pow_one (b:rr)]
 rw[←sub_le_iff_le_add',ld (by positivity)];linarith[ml P (sqn (n:rr)),ml N W.le,ml U (show 0<=(4*b+4*(b:rr)^2)*J by positivity),mr I (sqn J),pol (mpo W.le V) U 2,sqn J]
include hn h u in
lemma L74_s48 (I:P∈sh R K (b-1) r):
  let T:=th n b+pn n (1/1000)*pn n (52/100)^2/(n:rr)^2;let D:=ps R∩ii H;let f:=if ok H P then fw D P else 0
  exp (-(ei (b-1) r*T))*f<=pw b H P:=by
 intro T D f;by_cases O:ok H P
 ·have C:f<=exp ((#(ii P∩ii H):rr)*log 2):=by
   unfold f fw pwr;rw[ip O,exp_nat_mul,exp_log (by norm_num)];apply por (by norm_num);have B:=(sp.mp I).1.1;let Z:=bz D P
   have N (V)(z:V∈Z):∃ e∈ps V,e∈ii H:=by
    have⟨_,e,Q⟩:=mf.mp z;exact⟨e,(mi.mp Q).1,(mi.mp (mi.mp Q).2).2⟩
   choose! g J G using N
   refine ci g (fun V Y=>mi.mpr ⟨mb.mpr ⟨V,(mf.mp Y).1,J V Y⟩,G V Y⟩) ?_;intro V Y W F h;by_contra hn;have⟨x,E⟩:=pc.mp (show 0<#(g V) by rw[it _ (G V Y)];decide)
   exact dl.mp (B (mf.mp Y).1 (mf.mp F).1 hn) ((mpc.mp (J V Y)).1 E) ((mpc.mp (J W F)).1 (h ▸ E))
  have w:0<=T:=add_nonneg (pp hn h).2.2.2 (by unfold pn;positivity);refine (ml C (ep _).le).trans ?_;rw[←exp_add,L74_s9 _ _ _ O];apply exp_le_exp_of_le
  have v (e)(Q:e∈ii P):(if e∈ii H then log 2 else 0)-T<=(if e∈ii H then log 2 else -py b H e):=by
   by_cases X:e∈ii H
   ·rw[ip X,ip X];exact sub_le_self _ w
   rw[ine X,ine X,zero_sub];exact neg_le_neg (L74_s47 hn h u (it P Q) X)
  refine ltz ?_ (sl v);rw[sum_sub_distrib,←sf,fm,sc,sc,nsm,nsm,(fs I).1];exact loe (by ring)
 simp[f,pw,O]
include hn h u hr in
lemma L74_s49:
  let F:=ei (b-1) r;let J:=pn n (52/100);let A:=pn n (1/1000);let D:=ps R∩ii H;let C:=(F-A*J)/d M-(F/d M)^2;let T:=th n b+A*J^2/(n:rr)^2;let a:=normalizer b H K r R
  0<a∧#D*C-F*T-log 2<=log a:=by
 intro F J A D C T a;let S:=sh R K (b-1) r;have V:(0:rr)<#S:=nz.mpr (pc.mpr (br hn u hr).1);let f:=fun P:fa n=>if ok H P then fw D P else 0
 have U:exp (#D*C)*(#S/2)<=∑ P∈S,f P:=by
   have Q:=L74_s42 hn h u hr D (Subset.refl _);rw[←md];exact (dlr Q (by norm_num)).trans (L74_s30 hn h u hr D)
 have O (P)(N:P∈S):exp (-(F*T))*f P<=pw b H P:=L74_s48 hn h u N
 have X:exp (#D*C-F*T-log 2)<=a:=by
  change _<=(∑ P∈S,pw b H P)/#S;rw[ld V];refine ltz ?_ (sl O);rw[←msu];refine ltz ?_ (ml U (ep _).le);rw[exp_sub,exp_log (by norm_num),sub_eq_add_neg,exp_add];exact loe (by ring)
 have W:=(ep _).trans_le X;exact⟨W,(llp W).mpr X⟩
include hn u in
lemma L74_s50 (T:bitTilt b H)(Q:#R=M):
  let D:=ps R∩ii H
  (∑ e∈ps R,bias b H e)+d M*th n b<=#D*(1+th n b)+(n:rr)*pn n (5/100):=by
 intro D;let E:=free H univ
 have P (e)(_:e∈D):bias b H e+th n b<=1+th n b:=by
  have O:mass (fibers b H) (fun G=>indep G e)<=1:=by
   apply (dle (nz.mpr (pc.mpr u.he):(0:rr)<#(fibers b H))).mpr;rw[om];exact cl.mpr (card_filter_le _ _)
  unfold bias;linarith
 have Y:ps R\ii H⊆E:=by
  intro e Z;have⟨Z,N⟩:=ms.mp Z;exact ms.mpr ⟨mpc.mpr ⟨sv _,(mpc.mp Z).2⟩,N⟩
 have J:(∑ e∈ps R\ii H,(bias b H e+th n b))<=(n:rr)*pn n (5/100):=by
  refine (sl (s:=ps R\ii H) (fun e _=>le_abs_self (bias b H e+th n b))).trans ?_;refine (sum_le_sum_of_subset_of_nonneg Y (fun _ _ _=>abs_nonneg _)).trans (T.1.trans ?_);unfold pn;have I:(0:rr)<n:=by linarith[(bn hn).1]
  rw[show (105:rr)/100=1+5/100 by norm_num,ra I,rpow_one]
 have X:Disjoint (ps R\ii H) D:=dl.mpr fun _ Z W=>(ms.mp Z).2 (mi.mp W).2;have V:=aa J (sl P);rw[←sum_union X,show (ps R\ii H)∪D=ps R from sdiff_union_inter _ _,sa,sc,sc,nsm,nsm] at V;have Z:(#(ps R):rr)=d M:=by rw[ps,cp,Q,d]
 rw[Z,add_comm ((n:rr)*_)] at V;exact V
lemma L74_s51 {m N A J L W F E T B:rr}(Z:0< m)(Q:0<N)(x:100000<=A)(t:1<=J)(s:1<=L)(w:0<=F)(v:0<=T)(V:m^2<=16*N)(U:16*F<=m*A)(Y:E<=m*J)(I:m*T<=J)(q:A^6*J^2<=m*L)(o:A^6*L<=W)(l:B+N*T<=E*(1+T)+m*L):F/N*B-W<=E*((F-A*J)/N-(F/N)^2)-F*(T+A*J^2/m^2)-log 2:=by
 let p:=F/N
 have G:0<=p:=dn w Q.le;have R:1<=A:=by linarith
 have P:0<=A:=by linarith
 have O:0<=J:=by linarith
 have D:0<=L:=by linarith
 have X:m*p<=A:=by
  unfold p;rw[←md,dle Q];linarith[mr V P,ml U Z.le]
 have C:A^2*J^2<=m*L:=(mr (por R (by decide:2<=6)) (sqn J)).trans q;have u:A*J^2<=m*L:=(mr (by nlinarith:A<=A^2) (sqn J)).trans C;have j:A^2*J<=m*L:=(ml (by nlinarith:J<=J^2) (sqn A)).trans C
 have i:E*(A*J/N)<=16*L:=by
  rw[←md,dle Q];linarith[mr Y (mpo P O),ml u Z.le,mr V D]
 have h:E*p^2<=L:=by
  apply lml _ Z;linarith[mr Y (mpo Z.le (sqn p)),ml (pol (mpo Z.le G) X 2) O]
 have g:F*(A*J^2/m^2)<=L:=by
  rw[←md,dle (by positivity)];have f:F<=m*A:=by linarith
  linarith[mr f (mpo P (sqn J)),ml C Z.le]
 have e:p*(E*T)<=L:=by
  apply lml _ Z;linarith[mr Y (mpo (mpo Z.le G) v),mr X (mpo (mpo Z.le O) v),ml I (mpo P O),u]
 have c:p*(m*L)<=A*L:=by
  linarith[mr X D]
 have a:20*L+A*L<=W:=by
  have hx:20+A<=A^6:=by
   nlinarith[por R (by decide:2<=6)]
  linarith[mr hx D]
 have z:p*(N*T)=F*T:=by
  unfold p;rw[←ma,dc _ Q.ne']
 rw[sub_div];change p*B-W<=E*(p-A*J/N-p^2)-F*(T+A*J^2/m^2)-log 2;linarith[ml l G,log_two_lt_d9]
theorem L74 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r)
    (ht : bitTilt b H) : Normal b H M K r := by
 intro R hr a
 obtain⟨U,V⟩:=L74_s49 hn h u hr
 refine⟨U,ltz ?_ V⟩
 obtain⟨B,A,G,J,_,_,s,w⟩:=bd hn h
 obtain⟨_,_,_,m,N,F,F'⟩:=br hn u hr
 have X:=(bn hn).1
 have Y:16*ei (b-1) r<=(n:rr)*pn n (1/1000):=by
  have Z:16*(b:rr)^2<=pn n (1/1000):=by
    linarith [A,por B (by decide:2<=4),sqn (b:rr)]
  linarith [F',ml Z (cn (α:=rr) n)]
 obtain⟨ht',i⟩:=L74_s43 hn h u
 have i':=(cl (α:=rr)|>.mpr
  (cc (ir (s₁:=ps R) (s₂:=ii H)))).trans i
 exact L74_s51 (by linarith [X]) N G J (one_le_rpow X.le (by norm_num))
  F (pp hn h).2.2.2 m Y i' ht' s w (L74_s50 hn u ht hr)
end
def PointBound (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M → ∀ U : Block n, U.card = b →
    av (shapes R K (b-1) r) (fun P =>
      partWeight b H P * (pwr (pairs U ∩ inside P).card - 1)) ≤
        powN n (-82/100) * normalizer b H K r R
theorem L75_aux1 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    {e : Block n} (he : e.card = 2) :
    0 ≤ penalty b H e ∧ penalty b H e ≤ 3 * theta n b := by
  obtain ⟨hb,_,_,ht,hs⟩ := L74_aux1 hn h
  obtain ⟨hl,hu⟩ := L74_aux3 hn h H he
  have hd : 1 ≤ d b := by
    unfold d
    exact_mod_cast Nat.choose_pos hb
  have hd' : d b ≤ ((b : ℝ)+1)^2 := by
    nlinarith only [L66_aux5 b (by omega),Nat.cast_nonneg (α := ℝ) b]
  have he1 : theta n b ≤ 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hd ht,mul_le_mul_of_nonneg_right hd' ht,ht]
  have he2 : 0 ≤ 1-(d b-1)*theta n b := by
    linarith only [hs,mul_le_mul_of_nonneg_right hd' ht,ht]
  have he3 : 1-(d b-1)*theta n b ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hd ht]
  unfold penalty
  constructor
  · exact add_nonneg (mul_nonneg hl he2) (by positivity)
  linarith only [hu,ht,mul_le_mul_of_nonneg_left he3 hl,mul_le_mul_of_nonneg_left he1 ht]
theorem L75_aux2 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) (D : Fam n)
    (hd : ∀ e ∈ D, e.card = 2) :
    -(D.card : ℝ) * (3 * theta n b) ≤
      (∑ e ∈ D, if e ∈ inside H then Real.log 2 else -penalty b H e) ∧
    (∑ e ∈ D, if e ∈ inside H then Real.log 2 else -penalty b H e) ≤
      (D ∩ inside H).card * Real.log 2 := by
  constructor
  · have ht := (L74_aux1 hn h).2.2.2.1
    rw [neg_mul,← mul_neg,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    split
    · linarith only [Real.log_two_gt_d9,ht]
    linarith only [(L75_aux1 hn h H (hd e he)).2]
  · have he : D ∩ inside H = D.filter (fun e => e ∈ inside H) := by
      ext; simp
    rw [he,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e he
    split
    · exact le_rfl
    linarith only [(L75_aux1 hn h H (hd e he)).1]
theorem L75_aux3 {R : Block n} {c K : ℕ} {P : Fam n}
    (hp : P ∈ shapes R K c r) (v w : Fin n) :
    (inside P \ inside ((Equiv.swap v w).finsetCongr.finsetCongr P)).card ≤ 2*(c+1)^2 := by
  have h (U : Block n) (hu : U ∈ P) : (pairs U ∩ Finset.univ).card ≤ (c+1)^2 := by
    simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
    have ht := hp.1.2.2.2 U hu
    rw [Finset.inter_univ,pairs,Finset.card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  simpa only [Finset.inter_univ] using L74_aux10 hp v w Finset.univ _ h
section
open Finset Real Equiv
lemma L75_s1{a b c:ℝ}(h:a≤b)(k:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h k
lemma L75_s2{a b c:ℝ}(h:a≤b)(k:0≤c):c*a≤c*b:=mul_le_mul_of_nonneg_left h k
lemma L75_s3{i j:ℕ}(h:i≤j):(2:ℝ)^i≤2^j:=pow_le_pow_right₀ (by norm_num) h
lemma L75_s4{a:ℕ}(h:0<a):2*d a=(a:ℝ)*(a-1):=by
 have q:2*a.choose 2=a*(a-1):=by
  rw[Nat.choose_two_right]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self a))
 unfold d
 rw[←Nat.cast_one (R:=ℝ),←Nat.cast_sub (show 1≤a from h)]
 exact_mod_cast q
section
variable (hn:cutoff≤n)(h:Dense n b y)
include hn h
set_option maxHeartbeats 1400000 in
lemma L75_s5:1<(n:ℝ)∧10^14≤log n∧10^12≤(b:ℝ)∧b*log 2≤2*log n∧(2-1/10000)*log n≤((b:ℝ)-1)*log 2∧log b≤log n/10^5∧(b:ℝ)^10≤powN n (1/1000):=by
 have l:=log_two_gt_d9
 have m:=log_two_lt_d9
 have o:0<log 2:=by linarith only[l]
 have t (i:ℕ)(hi:(fun m:ℕ=>2^m)^[i+2] 10000≤n):1<(n:ℝ)∧10^14≤log n:=by
  have z (j:ℕ):10^15≤(fun m:ℕ=>2^m)^[j+1] 10000:=by
   induction j with
   | zero=>exact (show 10^15≤(2:ℕ)^60 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide:60≤10000))
   | succ j ih=>
    rw[Function.iterate_succ_apply']
    exact ih.trans Nat.lt_two_pow_self.le
  have g (k:ℕ)(e:10^15≤k)(f:2^k≤n):1<(n:ℝ)∧10^14≤log n:=by
   have u:(2:ℝ)^k≤n:=by exact_mod_cast f
   have a:(10:ℝ)^15≤k:=by exact_mod_cast e
   have w:=log_le_log (by positivity) u
   rw[log_pow] at w
   exact⟨lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by omega)) u,by linarith only[w,l,L75_s1 a o.le]⟩
  rw[show i+2=i+1+1 by rfl,Function.iterate_succ_apply'] at hi
  exact g _ (z i) hi
 have v:=t 3
 rw[show 3+2=5 by rfl] at v
 obtain⟨p,x⟩:=v hn
 clear hn
 have e:L n*log 2=log n:=div_mul_cancel₀ _ o.ne'
 have f:100≤L n:=by nlinarith only[x,o,m,e]
 have u:0<L n:=by linarith
 have d₀:=log_le_sub_one_of_pos (show 0<L n/2^20 by positivity)
 rw[log_div u.ne' (by positivity),log_pow] at d₀
 push_cast at d₀
 have y₀:log (L n)≤log n/200000:=by nlinarith only[f,e,l,m,d₀,x]
 have a:=log_le_log (show 0<(2:ℝ)^6 by norm_num)
  (show (2:ℝ)^6≤L n by linarith)
 rw[log_pow] at a
 push_cast at a
 have v:=abs_le.mp h.1
 unfold g at v
 have j:=L75_s1 v.1 o.le
 have i:=L75_s1 v.2 o.le
 rw[sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ o.ne',mul_assoc (2:ℝ),e] at j i
 have c:b*log 2≤2*log n:=by linarith
 have k:(2-1/10000)*log n≤((b:ℝ)-1)*log 2:=by linarith
 have q:10^12≤(b:ℝ):=by nlinarith only[k,o,m,x]
 have B:0<(b:ℝ):=by linarith
 have r:log b≤log n/10^5:=by
  have r:=log_le_log B (show (b:ℝ)≤2*L n by nlinarith only[c,e,o])
  rw[log_mul (by norm_num) u.ne'] at r
  linarith
 refine⟨p,x,q,c,k,r,?_⟩
 unfold powN
 apply (log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_pow,log_rpow (by linarith)]
 push_cast
 linarith
set_option maxHeartbeats 3500000 in
lemma L75_s6(hm:margin y)(hj:1≤j)(hj':j≤b-2):
  let c:=(1-pad y-1/10^5)*n
  ((b-1).choose j:ℝ)*(16*pwr ((j+1).choose 2)*((b-2).descFactorial j/(c^j:ℝ)))≤powN n (-822/1000):=by
 intro c
 obtain⟨p,x,q,g,k,r,_⟩:=L75_s5 hn h
 clear hn
 have l:=log_two_gt_d9
 have m:=log_two_lt_d9
 have o:0<log 2:=by linarith
 have B:0<(b:ℝ):=by linarith
 have N:0<(n:ℝ):=by linarith
 have b':=Nat.cast_pos.mp B
 have n':0<log n:=log_pos p
 have a:1≤(j:ℝ):=by exact_mod_cast hj
 have s:(j:ℝ)+2≤b:=by norm_cast;omega
 let z:=1-pad y-1/10^5
 have h0:=hm.2.1
 have h1:0≤pad y:=by unfold pad;linarith[hm.1]
 have Z:1/2≤z:=by unfold z;linarith
 have z0:0<z:=by linarith
 have hc:0<c:=mul_pos z0 N
 have u:=(Nat.cast_pos (α:=ℝ)).mpr (Nat.choose_pos (show j≤b-1 by omega))
 have v:=(Nat.cast_pos (α:=ℝ)).mpr (Nat.descFactorial_pos.mpr hj')
 have e:=L75_s4 (Nat.succ_pos j)
 push_cast at e
 have E:=congrArg (fun t=>t*log 2) e
 have t:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<16)
 unfold powN pwr
 apply (log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_mul u.ne' (by positivity),log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_div v.ne' (by positivity),log_pow,log_rpow N,show c=z*n from rfl,log_mul z0.ne' N.ne']
 unfold d at E
 have jt:=L75_s1 a n'.le
 by_cases w:(j:ℝ)≤b/2
 ·have f:(j:ℝ)*log 2≤log n:=by
   linarith[L75_s1 w o.le]
  have f':=L75_s2 f (sub_nonneg.mpr a)
  have F: -1≤log z:=by
   have A:=log_le_log (by norm_num) Z
   rw[log_div (by norm_num) (by norm_num),log_one] at A
   linarith
  have i:=log_le_log u (show ((b-1).choose j:ℝ)≤(b:ℝ)^j by
   exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le b 1) j))
  have i':=log_le_log v (show ((b-2).descFactorial j:ℝ)≤(b:ℝ)^j by
   exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le b 2) j))
  rw[log_pow] at i i'
  have j0:=Nat.cast_nonneg (α:=ℝ) j
  linarith[L75_s2 m.le j0,L75_s2 F j0,L75_s2 x j0,L75_s2 r j0]
 have y': -(b:ℝ)*log z≤(y+1772/10000)*log n:=by
  have f:0<1-pad y:=by linarith
  have i:=log_le_sub_one_of_pos (div_pos f z0)
  rw[log_div f.ne' z0.ne'] at i
  have r':(1-pad y)/z≤1+2/10^5:=by
   rw[div_le_iff₀ z0];unfold z;linarith
  have d': -(2*log z)≤(y+1772/10000)*log 2:=by
   linarith[(div_lt_iff₀ o).mp hm.2.2.1,L75_s1 hm.2.2.2.1 o.le]
  apply le_of_mul_le_mul_right _ o
  linarith only[L75_s1 d' n'.le,mul_le_mul_of_nonpos_right g (log_nonpos z0.le (by unfold z;linarith))]
 have L:d b*log 2+log b.factorial≤(b:ℝ)*log n - (1+y)*log n:=by
  have H:=h.2.1
  unfold nu powN at H
  have C:(0:ℝ)<n.choose b:=pos_of_mul_pos_left
   (H.symm ▸ (rpow_pos_of_pos N (1+y))) (by positivity)
  have F:=congrArg log H
  rw[log_mul C.ne' (by positivity),log_rpow (by norm_num),log_rpow N] at F
  have G:=Nat.descFactorial_le_pow n b
  rw[Nat.descFactorial_eq_factorial_mul_choose] at G
  have D:=(Nat.cast_pos (α:=ℝ)).mpr (Nat.factorial_pos b)
  have I:=log_le_log (mul_pos D C) (show (b.factorial:ℝ)*n.choose b≤(n:ℝ)^b by exact_mod_cast G)
  rw[log_mul D.ne' C.ne',log_pow] at I
  linarith
 have i:=log_le_log u (show ((b-1).choose j:ℝ)≤(b:ℝ)^(b-1-j) by
  rw[←Nat.choose_symm (by omega:j≤b-1)]
  exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le b 1) _))
 rw[log_pow,Nat.cast_sub (by omega:j≤b-1),Nat.cast_sub b',Nat.cast_one] at i
 have P:(b-2).descFactorial j≤b.factorial:=by
  apply le_trans _ (Nat.factorial_le (Nat.sub_le b 2))
  rw[←Nat.factorial_mul_descFactorial hj']
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
 have i':=log_le_log v (Nat.cast_le.mpr P)
 have f:12/10*log n≤((b:ℝ)+j-1)/2*log 2:=by
  linarith[L75_s1 (le_of_not_ge w) o.le]
 have F:=L75_s2 f (show (0:ℝ)≤b-2-j by linarith)
 linarith[congrArg (fun t=>t*log 2) (L75_s4 b'),L75_s2 r (show (0:ℝ)≤b-1-j by linarith),L75_s1 s n'.le,mul_le_mul_of_nonpos_right
   (show (j:ℝ)≤b by linarith) (log_nonpos z0.le (by unfold z;linarith))]
lemma L75_s7:10^10*(b:ℝ)^2*theta n b≤1∧0≤theta n b∧10^9*b*powN n (53/100)≤n∧2*b*b*powN n (-822/1000)≤powN n (-82/100)∧powN n (-82/100)≤1:=by
 obtain⟨p,_,q,_,_,_,t⟩:=L75_s5 hn h
 clear hn
 have N:0<(n:ℝ):=by linarith
 have B:0<(b:ℝ):=by linarith
 have f (s:ℕ)(e:s≤9):10^12*(b:ℝ)^s≤powN n (1/1000):=by
  apply le_trans _ t
  refine (L75_s1 q (by positivity)).trans ?_
  rw[←pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by omega)
 have m (x:ℝ)(s:ℕ)(e:s≤9):10^12*(b:ℝ)^s*powN n x≤powN n (1/1000+x):=by
  unfold powN
  rw[rpow_add N]
  exact L75_s1 (f s e) (by positivity)
 have a:2≤(n:ℝ):=by norm_cast at p ⊢
 have D:0<d n:=Nat.cast_pos.mpr (Nat.choose_pos (by exact_mod_cast a))
 have C:0≤d b:=Nat.cast_nonneg _
 refine⟨?_,by unfold theta;rw[h.2.1];unfold powN;positivity,?_,?_,?_⟩
 ·unfold theta
  rw[h.2.1,←mul_div_assoc,div_le_iff₀ D]
  have w:d b≤(b:ℝ)^2:=by unfold d;exact_mod_cast Nat.choose_le_pow _ _
  have z:powN n (1/1000+(1+y))≤(n:ℝ)^2:=by
   rw[←rpow_natCast]
   apply rpow_le_rpow_of_exponent_le p.le
   push_cast;linarith[h.2.2.2]
  have v:0≤powN n (1+y):=by unfold powN;positivity
  nlinarith only[(m (1+y) 4 (by decide)).trans z,L75_s1 w (mul_nonneg (sq_nonneg (b:ℝ)) v),L75_s4 (Nat.cast_pos.mp N),a]
 ·have v:=(m (53/100) 1 (by decide)).trans
   (rpow_le_rpow_of_exponent_le p.le (by norm_num:(1:ℝ)/1000+53/100≤1))
  rw[rpow_one] at v
  linarith
 ·have v:=(m (-822/1000) 2 (by decide)).trans
   (rpow_le_rpow_of_exponent_le p.le (by norm_num:(1:ℝ)/1000+ -822/1000≤-82/100))
  unfold powN at *
  linarith[rpow_pos_of_pos N (-82/100)]
 ·exact rpow_le_one_of_one_le_of_nonpos p.le (by norm_num)
lemma L75_s8(H:Fam n)
  {e:Block n}(he:e.card=2):0≤penalty b H e∧penalty b H e≤3*theta n b:=by
 obtain⟨p,_,q,_⟩:=L75_s5 hn h
 obtain⟨a,t,_⟩:=L75_s7 hn h
 have b2:2≤b:=by exact_mod_cast (show (2:ℝ)≤b by linarith)
 have n2:2≤n:=by simpa[he] using card_le_univ e
 have C:1≤d b:=by unfold d;exact_mod_cast Nat.choose_pos b2
 have D:0<d n:=Nat.cast_pos.mpr (Nat.choose_pos n2)
 let T:=(ordinary b H).filter fun U=>e∈free H U
 have f (U)(hu:U∈T):e⊆U∧U.card=b∧(pairs U∩inside H).card≤1:=by
  simp only[T,ordinary,exceptional,free,tests,pairs] at hu ⊢
  grind
 have i:T.card≤(n-2).choose (b-2):=by
  have j:(univ\e:Block n).card=n-2:=by simp[card_sdiff_of_subset,he]
  rw[←j,←card_powersetCard]
  apply card_le_card_of_injOn (fun U=>U\e)
  ·intro U hU
   obtain⟨u,g,_⟩:=f U hU
   exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),by rw[card_sdiff_of_subset u,g,he]⟩
  intro U hU V hV h'
  simpa[sdiff_union_of_subset (f U hU).1,sdiff_union_of_subset (f V hV).1] using congrArg (·∪e) h'
 have l:0≤localTheta b H e:=sum_nonneg fun _ _=>by unfold fair pwr;positivity
 have r:localTheta b H e≤2*theta n b:=by
  let w:=(2:ℝ)^(-d b)
  have wp:0<w:=by unfold w;positivity
  have g (U)(hu:U∈T):fair (free H U)≤2*w:=by
   obtain⟨_,k,z⟩:=f U hu
   have m:=card_sdiff_add_card_inter (pairs U) (inside H)
   rw[pairs,card_powersetCard,k] at m
   unfold fair free pwr w d
   rw[rpow_neg (by norm_num),rpow_natCast,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_succ']
   exact L75_s3 (by unfold pairs at z ⊢;omega)
  refine (sum_le_sum g).trans ?_
  rw[sum_const,nsmul_eq_mul]
  refine (L75_s1 (Nat.cast_le.mpr i) (by positivity:0≤2*w)).trans ?_
  unfold theta nu
  rw[←mul_div_assoc,le_div_iff₀ D]
  have s:(n.choose 2:ℝ)*(n-2).choose (b-2)=(n.choose b:ℝ)*b.choose 2:=by exact_mod_cast (Nat.choose_mul (n:=n) b2).symm
  unfold w d at *
  linarith only[congrArg (fun x=>x*(2:ℝ)^(-(b.choose 2:ℝ))) s]
 have v:=L75_s1 C t
 have u:=L75_s1 (show d b≤(b:ℝ)^2 by unfold d;exact_mod_cast Nat.choose_le_pow _ _) t
 unfold penalty
 exact⟨add_nonneg (mul_nonneg l (by linarith only[a,u,t])) (by positivity),by linarith only[r,t,L75_s2 v l,L75_s2 (show theta n b≤1 by linarith only[a,u,v]) t]⟩
end
variable {R U V J:Block n} {P:Fam n} {a v w:Fin n}
def L75_s9 (a:Fin n)(P:Fam n):=unionV (P.filter fun T=>a∈T)
lemma L75_s10(hp:P∈shapes R K (b-1) r):disj P∧unionV P=R∧P.card=K∧∀T∈P,1≤T.card∧T.card≤b-1:=by
 simp only[shapes,bins,mem_filter,mem_univ,true_and] at hp
 exact hp.1
lemma L75_s11(hd:disj P)(hv:V∈P)(ha:a∈V):L75_s9 a P=V:=by
 ext x
 have h (T)(t:T∈P)(u:a∈T):T=V:=by
  by_contra z
  exact disjoint_left.mp (hd t hv z) u ha
 simp[L75_s9,unionV]
 grind
lemma L75_s12(hp:P∈shapes R K (b-1) r)(ha:a∈R):L75_s9 a P∈P∧a∈L75_s9 a P∧L75_s9 a P⊆R∧(L75_s9 a P).card≤b-1:=by
 obtain⟨d,e,_,f⟩:=L75_s10 hp
 rw[←e] at ha ⊢
 obtain⟨T,t,u⟩:=mem_biUnion.mp ha
 rw[L75_s11 d t u]
 exact⟨t,u,fun _ g=>mem_biUnion.mpr ⟨T,t,g⟩,(f T t).2⟩
lemma L75_s13(hp:P∈shapes R K (b-1) r)(hv:v∈R)(hw:w∈R):
  let T:=(swap v w).finsetCongr.finsetCongr
  T P∈shapes R K (b-1) r∧T (T P)=P:=by
 intro T
 let s:=swap v w
 refine⟨?_,T.symm_apply_apply P⟩
 simp only[shapes,bins,mem_filter,mem_univ,true_and] at hp ⊢
 obtain⟨⟨d,e,i,j⟩,f⟩:=hp
 refine⟨⟨?_,?_,?_,?_⟩,?_⟩
 ·intro A hA B hB h
  obtain⟨U,u,rfl⟩:=mem_map.mp hA
  obtain⟨V,t,rfl⟩:=mem_map.mp hB
  exact (Finset.disjoint_map _).mpr (d u t (by grind))
 ·have g:unionV (T P)=s.finsetCongr (unionV P):=by
   ext x
   rw[finsetCongr_apply s (unionV P),mem_map_equiv]
   simp only[T,unionV,mem_biUnion,id_eq,finsetCongr_apply,Finset.mem_map,exists_exists_and_eq_and]
   exact exists_congr fun V=>and_congr_right fun _=>mem_map_equiv (f:=s)
  rw[g,e]
  ext x
  rw[finsetCongr_apply,mem_map_equiv]
  change swap v w x∈R↔_
  rw[swap_apply_def]
  split_ifs<;>grind
 ·exact (card_map _).trans i
 ·intro V hV
  obtain⟨U,t,rfl⟩:=mem_map.mp hV
  simpa using j U t
 intro l hl
 simpa[T,finsetCongr_apply,filter_map] using f l hl
lemma L75_s14(e:Block n)(hv:v∉e)(hw:w∉e)(V:Block n):e∈pairs ((swap v w).finsetCongr V)↔e∈pairs V:=by
 have E:(swap v w).finsetCongr e=e:=by
  ext x
  rw[finsetCongr_apply,mem_map_equiv]
  change swap v w x∈e↔_
  rw[swap_apply_def]
  split_ifs<;>grind
 have i:e⊆(swap v w).finsetCongr V↔e⊆V:=by
  conv=>lhs;lhs;rw[←E]
  exact map_subset_map
 simp only[pairs,mem_powersetCard,i]
lemma L75_s15(e:Block n)(hv:v∉e)(hw:w∉e)(he:e∈inside P):e∈inside ((swap v w).finsetCongr.finsetCongr P):=by
 obtain⟨U,u,t⟩:=mem_biUnion.mp he
 exact mem_biUnion.mpr ⟨_,mem_map.mpr ⟨U,u,rfl⟩,(L75_s14 e hv hw U).mpr t⟩
lemma L75_s16(hp:P∈shapes R K (b-1) r)(hv:v∈R)(hw:w∈R):(inside P\inside ((swap v w).finsetCongr.finsetCongr P)).card≤2*b^2:=by
 have d (x:Fin n) {e:Block n}(i:e∈inside P)(t:x∈e):e∈pairs (L75_s9 x P):=by
  obtain⟨V,u,z⟩:=mem_biUnion.mp i
  rwa[L75_s11 (L75_s10 hp).1 u ((mem_powersetCard.mp z).1 t)]
 have m (x:Fin n)(t:x∈R):(pairs (L75_s9 x P)).card≤b^2:=by
  rw[pairs,card_powersetCard]
  have:=(L75_s12 hp t).2.2.2
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
 rw[two_mul]
 refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add (m v hv) (m w hw)))
 intro e he
 obtain⟨a,c⟩:=mem_sdiff.mp he
 exact mem_union.mpr (by by_contra! f;exact c (L75_s15 e (mt (d v a) f.1) (mt (d w a) f.2) a))
lemma L75_s17{α β:Type}[DecidableEq β] (s:Finset α)(f:α→Finset β)
  {c:ℝ}(h:∀x∈s,((f x).card:ℝ)≤c):((s.biUnion f).card:ℝ)≤ s.card*c:=by
 refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
 rw[Nat.cast_sum]
 simpa using sum_le_sum h
lemma L75_s18(hn:cutoff≤n)(h:Dense n b y)(hm:margin y)(u:Batch n b k y H M K r)(hr:R.card=M)(hp:P∈shapes R K (b-1) r)(hc:capOK H P)(hu:U.card=b):∃D⊆R,(1-pad y-1/10^5)*n*(1+1/10^6)≤D.card∧∀w∈D,w∉U∧w∉unionV (inside P∩inside H)∧capOK H ((swap v w).finsetCongr.finsetCongr P):=by
 let N (v:Fin n):=unionV ((inside H).filter fun e=>v∈e)
 let A:=fun x=>L75_s9 x P
 let C:=unionV (inside P∩inside H)
 let B:=U∪C∪(A v).biUnion N∪(N v).biUnion A
 refine⟨R\B,sdiff_subset,?_,?_⟩
 ·have m:(1-pad y)*n≤M:=by
   obtain⟨Q,hQ⟩:=u.ne
   obtain⟨t,i,_⟩:=mem_filter.mp hQ
   have e:=(mem_filter.mp (mem_filter.mp t).1).2.2
   have j:((leftV Q).card:ℝ)+(unionV Q).card=n:=by
    norm_cast
    simpa[leftV] using card_sdiff_add_card_eq_card (subset_univ (unionV Q))
   rw[i] at j
   linarith only[e,j]
  obtain⟨p,_,q,_⟩:=L75_s5 hn h
  have hk:(0:ℝ)<K:=Nat.cast_pos.mpr u.params.2.2.1
  have t:10^9*(K:ℝ)≤n:=by
   have i:10^9≤(M:ℝ)/K:=by
    linarith only[(abs_le.mp u.params.2.2.2.1).1,(abs_le.mp h.1).2,q]
   exact ((le_div_iff₀ hk).mp i).trans (Nat.cast_le.mpr u.params.2.1)
  have g (e:Block n)(he:e∈inside H):(e.card:ℝ)≤2:=by
   obtain⟨T,_,a⟩:=mem_biUnion.mp he
   exact_mod_cast (mem_powersetCard.mp a).2.le
  have c:(C.card:ℝ)≤K*8:=by
   have i:=card_biUnion_le_card_mul P (fun T=>pairs T∩inside H) 4 hc
   rw[←biUnion_inter,(L75_s10 hp).2.2.1] at i
   have l:=card_biUnion_le_card_mul (inside P∩inside H) id 2 (fun e a=>by exact_mod_cast g e (mem_inter.mp a).2)
   exact_mod_cast l.trans ((Nat.mul_le_mul_right 2 i).trans (by omega))
  let d:=powN n (53/100)
  have rN (x):((N x).card:ℝ)≤d*2:=by
   refine (L75_s17 _ id (c:=2) (fun e a=>g e (mem_filter.mp a).1)).trans (L75_s1 ?_ (by norm_num))
   have i:=(u.hg.1.1 x).trans (rpow_le_rpow_of_exponent_le p.le
    (show max 0 y+1/10000≤53/100 by rw[_root_.max_def];split<;>linarith only[h.2.2.2]))
   unfold num at i
   convert! i using 3
   ext;simp
  have rA (x):((A x).card:ℝ)≤b:=by
   by_cases i:x∈R
   ·exact Nat.cast_le.mpr ((L75_s12 hp i).2.2.2.trans (Nat.sub_le _ _))
   have l:P.filter (fun T=>x∈T)=∅:=by
    rw[←(L75_s10 hp).2.1] at i
    simp[unionV] at i
    exact filter_eq_empty_iff.mpr i
   simp[A,L75_s9,unionV,l]
  have d1:1≤d:=one_le_rpow p.le (by norm_num)
  have i:=(L75_s17 (A v) N (fun x _=>rN x)).trans
   (L75_s1 (rA v) (by linarith only[d1]:0≤d*2))
  have j:=(L75_s17 (N v) A (fun x _=>rA x)).trans
   (L75_s1 (rN v) (Nat.cast_nonneg _))
  have l (X Y:Block n):((X∪Y).card:ℝ)≤X.card+(Y.card:ℝ):=by
   exact_mod_cast card_union_le X Y
  have o:(B.card:ℝ)≤b+K*8+b*(d*2)+d*2*b:= (l _ _).trans (add_le_add ((l _ _).trans (add_le_add
    ((l _ _).trans (add_le_add (Nat.cast_le.mpr hu.le) c)) i)) j)
  have a:(R.card:ℝ)≤(R\B).card+(B.card:ℝ):=by exact_mod_cast card_le_card_sdiff_add_card
  rw[hr] at a
  have e:10^9*b*d≤n:=(L75_s7 hn h).2.2.1
  linarith only[a,o,m,t,e,p,L75_s2 d1 (Nat.cast_nonneg (α:=ℝ) b),mul_nonneg (show 0≤pad y by unfold pad;linarith only[hm.1]) (Nat.cast_nonneg (α:=ℝ) n)]
 intro w hw
 have z:w∉B:=(mem_sdiff.mp hw).2
 simp only[B,mem_union,not_or] at z
 refine⟨z.1.1.1,z.1.1.2,?_⟩
 intro V hV
 obtain⟨T,t,rfl⟩:=mem_map.mp hV
 refine (card_le_card ?_).trans (hc T t)
 intro e he
 obtain⟨i,j⟩:=mem_inter.mp he
 obtain⟨s,d⟩:=mem_powersetCard.mp i
 have E (x)(hx:x∈e):swap v w x∈T:=(mem_map_equiv (f:=swap v w)).mp (s hx)
 have g (x):∃l∈e,l≠x:=by
  obtain⟨u,v,q,rfl⟩:=card_eq_two.mp d
  by_contra! k
  exact q ((k u (by simp)).trans (k v (by simp)).symm)
 have r:v∉e:=by
  intro a
  obtain⟨x,b,c⟩:=g v
  have y:=E v a
  rw[swap_apply_left] at y
  refine z.2 (mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨j,a⟩,b⟩,?_⟩)
  have m:x∈T:=by have:=E x b;rw[swap_apply_def] at this;split_ifs at this<;>grind
  rwa[show A x=T from L75_s11 (L75_s10 hp).1 t m]
 have l:w∉e:=by
  intro a
  obtain⟨x,b,c⟩:=g w
  have y:=E w a
  rw[swap_apply_right] at y
  refine z.1.2 (mem_biUnion.mpr ⟨x,?_,mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨j,b⟩,a⟩⟩)
  have m:=E x b
  rw[swap_apply_of_ne_of_ne (show x≠v by grind) c] at m
  rwa[show A v=T from L75_s11 (L75_s10 hp).1 t y]
 exact mem_inter.mpr ⟨(L75_s14 e r l T).mp i,j⟩
def L75_s19 (b:ℕ)(H:Fam n)(e:Block n):=if e∈inside H then 0 else penalty b H e
def L75_s20 (b:ℕ)(H:Fam n)(a:Fin n)(P:Fam n):=if capOK H P then
  pwr ((inside P∩inside H)\pairs (L75_s9 a P)).card *
   exp (-(∑e∈inside P,L75_s19 b H e))
 else 0
lemma L75_s21(b:ℕ)(H P:Fam n):0≤partWeight b H P:=by
 unfold partWeight
 split
 ·exact prod_nonneg fun _ _=>by split<;>positivity
 exact le_rfl
lemma L75_s22(hp:P∈shapes R K (b-1) r)(ha:a∈R)(H:Fam n):partWeight b H P≤16*L75_s20 b H a P∧L75_s20 b H a P≤partWeight b H P:=by
 by_cases hc:capOK H P
 ·have g:partWeight b H P=pwr (inside P∩inside H).card *
    exp (-(∑e∈inside P,L75_s19 b H e)):=by
   unfold partWeight pwr
   rw[if_pos hc,←prod_const,←sum_neg_distrib,exp_sum]
   rw[←filter_mem_eq_inter,prod_filter,←prod_mul_distrib]
   exact prod_congr rfl fun e _=>by unfold L75_s19;split<;>simp
  have j:=hc _ (L75_s12 hp ha).1
  let D:=inside P∩inside H
  let E:=pairs (L75_s9 a P)
  have m:D.card≤4+(D\E).card:=by
   have i:(D∩E).card≤4:=(card_le_card (show D∩E⊆E∩inside H by
    intro t;simp[D];tauto)).trans j
   have:=card_sdiff_add_card_inter D E
   omega
  rw[g,L75_s20,if_pos hc,←mul_assoc]
  constructor<;>apply L75_s1 _ (exp_pos _).le
  ·unfold pwr
   rw[show (16:ℝ)=2^4 by norm_num,←pow_add]
   exact L75_s3 m
  exact L75_s3 (card_le_card sdiff_subset)
 simp[partWeight,L75_s20,hc]
lemma L75_s23(hn:cutoff≤n)(h:Dense n b y)(hp:P∈shapes R K (b-1) r)(hq:V∈P)(hv:v∈R)(hw:w∈R)(ha:a∈V)(hv':v∈V)
  (m:L75_s9 a ((swap v w).finsetCongr.finsetCongr P)=(swap v w).finsetCongr V)(h3:w∉unionV (inside P∩inside H))(hc:capOK H P)(hd:capOK H ((swap v w).finsetCongr.finsetCongr P)):L75_s20 b H a P≤(1+1/10^6)*L75_s20 b H a ((swap v w).finsetCongr.finsetCongr P):=by
 let s:=swap v w
 let Q:=s.finsetCongr.finsetCongr P
 have g:Q∈shapes R K (b-1) r:=(L75_s13 hp hv hw).1
 have j:(inside P∩inside H)\pairs (L75_s9 a P)⊆
   (inside Q∩inside H)\pairs (L75_s9 a Q):=by
  rw[L75_s11 (L75_s10 hp).1 hq ha,m]
  intro e he
  obtain⟨i,k⟩:=mem_sdiff.mp he
  obtain⟨l,o⟩:=mem_inter.mp i
  have w':w∉e:=fun t=>h3 (mem_biUnion.mpr ⟨e,i,t⟩)
  have v':v∉e:=by
   obtain⟨T,t,u⟩:=mem_biUnion.mp l
   exact fun r=>disjoint_left.mp ((L75_s10 hp).1 t hq (by grind))
    ((mem_powersetCard.mp u).1 r) hv'
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨L75_s15 e v' w' l,o⟩,mt (L75_s14 e v' w' V).mp k⟩
 let f:=L75_s19 b H
 have t {S:Fam n} (e)(i:e∈inside S):0≤f e∧f e≤3*theta n b:=by
  obtain⟨T,_,d⟩:=mem_biUnion.mp i
  unfold f L75_s19
  split
  ·exact⟨le_rfl,by linarith only[(L75_s7 hn h).2.1]⟩
  exact L75_s8 hn h H (mem_powersetCard.mp d).2
 have i:=sum_le_sum_of_subset_of_nonneg (f:=f) (show inside Q∩inside P⊆inside P from inter_subset_right) (fun e h _=>(t e h).1)
 have l:((inside Q\inside P).card:ℝ)≤2*(b:ℝ)^2:=by
  have u:=L75_s16 g hv hw
  rw[(L75_s13 hp hv hw).2] at u
  exact_mod_cast u
 have k:=sum_le_sum (s:=inside Q\inside P) (fun e he=>(t e (mem_sdiff.mp he).1).2)
 rw[sum_const,nsmul_eq_mul] at k
 have W: -(∑e∈inside P,f e)≤1/10^7+-(∑e∈inside Q,f e):=by
  linarith only[i,k,sum_inter_add_sum_sdiff (inside Q) (inside P) f,(L75_s7 hn h).1,L75_s1 l (L75_s7 hn h).2.1]
 have B:=exp_le_exp_of_le W
 rw[exp_add] at B
 rw[L75_s20,L75_s20,if_pos hc,if_pos hd,mul_left_comm (1+1/10^6:ℝ)]
 refine mul_le_mul (L75_s3 (card_le_card j))
  (B.trans ?_) (exp_pos _).le (by unfold pwr;positivity)
 apply L75_s1 _ (exp_pos _).le
 exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
lemma L75_s24{α β:Type}[DecidableEq β] (S:Finset α)(R:Finset β)
  (X Y:α→Prop) [DecidablePred X] [DecidablePred Y](w:α→ℝ)(T:β→α→α)(I:α→Finset β)(q c z:ℝ)(hq:0<q)(hw:∀P∈S,0≤w P)(ht:∀v∈R,∀P∈S,T v P∈S∧T v (T v P)=P)(hi:∀P∈S,Y P→((I P).card:ℝ)≤z)(hs:∀P∈S,X P→w P≠0→∃D⊆R,c*q≤D.card∧∀v∈D,Y (T v P)∧v∈I (T v P)∧w P≤q*w (T v P)):c*(∑P∈S with X P,w P)≤z*∑P∈S with Y P,w P:=by
 let g:=fun P v=>if Y P∧v∈I P then q*w P else 0
 have hg (P)(hp:P∈S) (v):0≤g P v:=by
  have:=hw P hp
  unfold g
  split<;>positivity
 have hu (P)(hp:P∈S):∑v∈R,g P v≤q*z*(if Y P then w P else 0):=by
  unfold g
  by_cases hy:Y P
  ·simp only[hy,true_and,ite_true]
   rw[←sum_filter,sum_const,nsmul_eq_mul,mul_comm q z,mul_assoc z]
   exact L75_s1 ((Nat.cast_le.mpr (card_le_card fun _ h=>(mem_filter.mp h).2)).trans
    (hi P hp hy)) (mul_nonneg hq.le (hw P hp))
  simp[hy]
 have hl (P)(hp:P∈S):q*c*(if X P then w P else 0)≤∑v∈R,g (T v P) v:=by
  have p (v)(hv:v∈R):=hg _ (ht v hv P hp).1 v
  have hpos:=sum_nonneg p
  split
  next hx=>
   by_cases h0:w P=0
   ·rwa[h0,mul_zero]
   obtain⟨D,hd,hk,hr⟩:=hs P hp hx h0
   rw[mul_comm q]
   refine (L75_s1 hk (hw P hp)).trans ?_
   rw[←nsmul_eq_mul,←sum_const]
   refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd (fun v hv _=>p v hv))
   apply sum_le_sum
   intro v hv
   obtain⟨h1,h2,h3⟩:=hr v hv
   simpa[g,h1,h2] using h3
  next=>rwa[mul_zero]
 apply le_of_mul_le_mul_left _ hq
 rw[←mul_assoc,←mul_assoc q z,sum_filter,sum_filter,mul_sum,mul_sum (a:=q*z)]
 refine (sum_le_sum hl).trans (le_trans ?_ (sum_le_sum hu))
 rw[sum_comm,sum_comm (s:=S)]
 apply sum_le_sum
 intro v hv
 have e (P)(h:P∈S):=(ht v hv P h).1
 have f (P)(h:P∈S):=(ht v hv P h).2
 exact le_of_eq (sum_nbij' (T v) (T v) e e f f (fun _ _=>rfl))
def L75_s25 (U:Block n)(P:Fam n):=pwr (pairs U∩inside P).card
def L75_s26 (b:ℕ)(H:Fam n)(U:Block n)(a:Fin n)(J:Block n)(P:Fam n):=if insert a J⊆L75_s9 a P then
  pwr ((J.card+1).choose 2)*(partWeight b H P*L75_s25 (U\insert a J) P)
 else 0
lemma L75_s27(hn:cutoff≤n)(h:Dense n b y)(hm:margin y)(u:Batch n b k y H M K r)(hr:R.card=M)(hu:U.card=b)(ha:a∈U)(hj:J⊆U.erase a):
  let S:=shapes R K (b-1) r
  let c:=(1-pad y-1/10^5)*n
  (∑P∈S,L75_s26 b H U a J P)≤16*pwr ((J.card+1).choose 2)*((b-2).descFactorial J.card/(c^J.card:ℝ)) *
   ∑P∈S,partWeight b H P*L75_s25 U P:=by
 intro S c
 let A:=L75_s9 a
 let F:=U\insert a J
 let w (P:Fam n):=partWeight b H P*L75_s25 U P
 let z (P:Fam n):=L75_s20 b H a P*L75_s25 F P
 have hz (P) (_:P∈S):0≤z P:=by
  unfold z L75_s20 L75_s25 pwr
  split<;>positivity
 have hc:0<c:=mul_pos (by linarith only[hm.2.1]) (by linarith only[(L75_s5 hn h).1])
 let D:=S.filter fun P=>insert a J⊆A P
 have s:0≤∑P∈S,w P:=sum_nonneg fun P _=>
  mul_nonneg (L75_s21 _ _ _) (by unfold L75_s25 pwr;positivity)
 unfold L75_s26
 rw[←sum_filter,←mul_sum]
 by_cases l:D.Nonempty
 case neg=>
  change _*(∑P∈D,_)≤_
  rw[not_nonempty_iff_eq_empty.mp l,sum_empty,mul_zero]
  exact mul_nonneg (by unfold pwr;positivity) s
 obtain⟨P,hP⟩:=l
 obtain⟨t,i⟩:=mem_filter.mp hP
 have ar:insert a J⊆R:=by
  rw[←(L75_s10 t).2.1]
  exact Subset.trans i (biUnion_subset_iff_forall_subset.mpr fun T t=>subset_biUnion_of_mem id (mem_filter.mp t).1)
 obtain⟨aR,jR⟩:=insert_subset_iff.mp ar
 have jU:J⊆U:=by grind
 have ja:a∉J:=by grind
 have main (B:Block n)(hB:B⊆J):(∑P∈S with B⊆A P,z P)≤((b-2).descFactorial B.card:ℝ)/c^B.card*∑P∈S,z P:=by
  induction B using Finset.induction_on with
  | empty=>simp
  | @insert v B hv ih=>
   obtain⟨vj,bj⟩:=insert_subset_iff.mp hB
   have vR:=jR vj
   have av:a≠v:=by grind
   let T:=fun w=>(swap v w).finsetCongr.finsetCongr
   apply le_of_mul_le_mul_left _ hc
   refine le_trans (L75_s24 S R (fun P=>insert v B⊆A P) (fun P=>B⊆A P) z (fun w P=>T w P) (fun P=>A P\insert a B)
    (1+1/10^6) c ((b-2-B.card:ℕ):ℝ) (by norm_num) hz (fun w hw P hp=>L75_s13 hp vR hw) ?_ ?_) ?_
   ·intro P hp hh
    obtain⟨_,m,_,o⟩:=L75_s12 hp aR
    unfold A at hh ⊢
    rw[card_sdiff_of_subset (insert_subset_iff.mpr ⟨m,hh⟩),card_insert_of_notMem (by grind)]
    exact Nat.cast_le.mpr (by omega)
   ·intro P hp x ne
    have cp:capOK H P:=by by_contra g;simp[z,L75_s20,g] at ne
    obtain⟨G,g,e,q⟩:=L75_s18 (v:=v) hn h hm u hr hp cp hu
    refine⟨G,g,e,?_⟩
    intro w hw
    obtain⟨wu,ww,cq⟩:=q w hw
    obtain⟨va,ba⟩:=insert_subset_iff.mp x
    have aw:a≠w:=by grind
    have wR:=g hw
    have ap:=L75_s12 hp aR
    have i:A (T w P)=(swap v w).finsetCongr (A P):=L75_s11 (L75_s10 (L75_s13 hp vR wR).1).1 (mem_map.mpr ⟨_,ap.1,rfl⟩)
      (mem_map.mpr ⟨a,ap.2.1,swap_apply_of_ne_of_ne av aw⟩)
    have f:B⊆A (T w P):=by
     rw[i]
     intro x hx
     exact mem_map.mpr ⟨x,ba hx,swap_apply_of_ne_of_ne (by grind) (by grind)⟩
    refine⟨f,?_,?_⟩
    ·rw[i]
     exact mem_sdiff.mpr ⟨mem_map.mpr ⟨v,va,swap_apply_left v w⟩,by grind⟩
    have k:pairs F∩inside P⊆pairs F∩inside (T w P):=by
     intro e he
     obtain⟨i,j⟩:=mem_inter.mp he
     have y:=(mem_powersetCard.mp i).1
     exact mem_inter.mpr ⟨i,L75_s15 e (by grind) (by grind) j⟩
    unfold z
    rw[←mul_assoc]
    exact mul_le_mul (L75_s23 hn h hp ap.1 vR wR ap.2.1 va i ww cp cq)
     (L75_s3 (card_le_card k)) (by unfold L75_s25 pwr;positivity) (by unfold L75_s20 pwr;split<;>positivity)
   ·refine (L75_s2 (ih bj) (Nat.cast_nonneg _)).trans ?_
    rw[card_insert_of_notMem hv,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
    exact le_of_eq (by field_simp)
 have upper (P)(hp:P∈S):z P≤w P:=by
  have k:pairs F∩inside P⊆pairs U∩inside P:=inter_subset_inter (powersetCard_mono sdiff_subset) (Subset.refl _)
  exact mul_le_mul (L75_s22 hp aR H).2
   (L75_s3 (card_le_card k)) (by unfold L75_s25 pwr;positivity) (L75_s21 _ _ _)
 have lower (P)(hp:P∈D):partWeight b H P*L75_s25 F P≤16*z P:=by
  unfold z
  rw[←mul_assoc]
  exact L75_s1 (L75_s22 (mem_filter.mp hp).1 aR H).1 (by unfold L75_s25 pwr;positivity)
 have l:=sum_le_sum lower
 rw[←mul_sum] at l
 have e:D=S.filter (fun P=>J⊆A P):=by
  apply filter_congr
  intro P hp
  rw[insert_subset_iff,and_iff_right (L75_s12 hp aR).2.1]
 have r:=(main J (Subset.refl _)).trans (L75_s2 (sum_le_sum upper) (by positivity))
 rw[←e] at r
 refine (L75_s2 (l.trans (L75_s2 r (by norm_num))) (show 0≤pwr ((J.card+1).choose 2) by unfold pwr;positivity)).trans ?_
 exact le_of_eq (by unfold w;ring)
lemma L75_s28(hp:P∈shapes R K (b-1) r)(U:Block n)(H:Fam n):partWeight b H P*(L75_s25 U P - 1)≤∑a∈U,∑j∈Icc 1 (b-2),∑J∈(U.erase a).powersetCard j,L75_s26 b H U a J P:=by
 have h:=L75_s21 b H P
 have o (x:Fin n)(J:Block n):0≤L75_s26 b H U x J P:=by
  unfold L75_s26 L75_s25 pwr
  split<;>positivity
 have i (x:Fin n)(j:ℕ):0≤∑J∈(U.erase x).powersetCard j,L75_s26 b H U x J P:=sum_nonneg fun _ _=>o _ _
 by_cases z:(pairs U∩inside P).Nonempty
 case neg=>
  simp only[L75_s25,not_nonempty_iff_eq_empty.mp z,card_empty,pwr,pow_zero,sub_self,mul_zero]
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>i _ _
 obtain⟨e,he⟩:=z
 obtain⟨u,l⟩:=mem_inter.mp he
 obtain⟨V,t,v⟩:=mem_biUnion.mp l
 obtain⟨s,d⟩:=mem_powersetCard.mp u
 have g:2≤(U∩V).card:=d ▸ card_le_card (subset_inter s (mem_powersetCard.mp v).1)
 obtain⟨a,m⟩:=card_pos.mp (show 0<(U∩V).card by omega)
 obtain⟨au,av⟩:=mem_inter.mp m
 let J:=(U∩V).erase a
 have f:insert a J=U∩V:=insert_erase m
 have d:J.card+1=(U∩V).card:=card_erase_add_one m
 have j:J.card∈Icc 1 (b-2):=by
  have:=(L75_s10 hp).2.2.2 V t
  have:=card_le_card (show U∩V⊆V from inter_subset_right)
  rw[mem_Icc];omega
 have r:J∈(U.erase a).powersetCard J.card:=mem_powersetCard.mpr
  ⟨erase_subset_erase _ inter_subset_left,rfl⟩
 refine le_trans ?_ (single_le_sum (fun x _=>sum_nonneg fun j _=>i x j) au)
 refine le_trans ?_ (single_le_sum (fun j _=>i a j) j)
 refine le_trans ?_ (single_le_sum (fun J _=>o a J) r)
 rw[L75_s26,L75_s11 (L75_s10 hp).1 t av,f,if_pos inter_subset_right,d,mul_left_comm]
 apply L75_s2 _ h
 have s:pairs U∩inside P⊆pairs (U∩V)∪(pairs (U\(U∩V))∩inside P):=by
  intro e he
  obtain⟨a,c⟩:=mem_inter.mp he
  obtain⟨T,x,y⟩:=mem_biUnion.mp c
  have h:T=V∨Disjoint T V:=or_iff_not_imp_left.mpr ((L75_s10 hp).1 x t)
  simp only[mem_union,mem_inter,pairs,mem_powersetCard] at a y ⊢
  grind[Finset.disjoint_left]
 have q:=(card_le_card s).trans (card_union_le _ _)
 simp only[pairs,card_powersetCard] at q
 unfold L75_s25 pwr
 rw[←pow_add]
 exact (sub_le_self _ zero_le_one).trans (L75_s3 q)
theorem L75 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (ha : Normal b H M K r) : PointBound b H M K r := by
 intro R hr U hu
 let S:=shapes R K (b-1) r
 let w:=partWeight b H
 let Z:=∑P∈S,w P
 let X:=∑P∈S,w P*L75_s25 U P
 let E:=powN n (-822/1000)
 have x:0≤X:=sum_nonneg fun P _=>
  mul_nonneg (L75_s21 _ _ _) (by unfold L75_s25 pwr;positivity)
 have e:0≤E:=by unfold E powN;positivity
 have g (a)(ha:a∈U) (j)(hj:j∈Icc 1 (b-2)):(∑J∈(U.erase a).powersetCard j,∑P∈S,L75_s26 b H U a J P)≤E*X:=by
  obtain⟨i,l⟩:=mem_Icc.mp hj
  have t (J)(hJ:J∈(U.erase a).powersetCard j):(∑P∈S,L75_s26 b H U a J P)≤
     16*pwr ((j+1).choose 2)*((b-2).descFactorial j /
      (((1-pad y-1/10^5)*n)^j:ℝ))*X:=by
   obtain⟨s,d⟩:=mem_powersetCard.mp hJ
   rw[←d]
   exact L75_s27 hn h hm u hr hu ha s
  refine (sum_le_sum t).trans ?_
  rw[sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem ha,hu,←mul_assoc]
  exact L75_s1 (L75_s6 hn h hm i l) x
 have k (a)(ha:a∈U):(∑P∈S,∑j∈Icc 1 (b-2),∑J∈(U.erase a).powersetCard j,
    L75_s26 b H U a J P)≤b*(E*X):=by
  rw[sum_comm]
  refine le_trans ?_ ((sum_le_sum (g a ha)).trans ?_)
  ·exact le_of_eq (sum_congr rfl fun _ _=>sum_comm)
  rw[sum_const,nsmul_eq_mul,Nat.card_Icc]
  exact L75_s1 (Nat.cast_le.mpr (by omega)) (by positivity)
 have r:=sum_le_sum (s:=S) (fun P hp=>L75_s28 hp U H)
 simp only[mul_sub,mul_one,sum_sub_distrib] at r
 rw[sum_comm (s:=S) (t:=U)] at r
 have t:=r.trans (sum_le_sum k)
 rw[sum_const,nsmul_eq_mul,hu] at t
 change X-Z≤_ at t
 obtain⟨m,l⟩:=(L75_s7 hn h).2.2.2
 have p:X-Z≤powN n (-82/100)/2*X:=by
  unfold E at t
  linarith only[t,L75_s1 m x]
 have f:X≤2*Z:=by linarith only[p,L75_s1 l x]
 unfold normalizer av
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 simp only[mul_sub,mul_one,sum_sub_distrib]
 change X-Z≤powN n (-82/100)*Z
 linarith only[p,L75_s2 f (show 0≤powN n (-82/100) by unfold powN;positivity)]
end
theorem L76_aux1 (hn : cutoff ≤ n) (h : Dense n b y) {P Q : Fam n}
    (hp : capOK H P) (hq : capOK H Q)
    (hl : ((inside P \ inside Q) ∩ inside H).card ≤ 8)
    (hg : (inside Q \ inside P).card ≤ 2*(b+1)^2) :
    partWeight b H P ≤ 1024 * partWeight b H Q := by
  let f := fun e => if e ∈ inside H then Real.log 2 else -penalty b H e
  have hx (A B : Fam n) :
      (∑ e ∈ inside A \ inside B, f e) + (∑ e ∈ inside A ∩ inside B, f e) =
      ∑ e ∈ inside A, f e := by
    have hd : Disjoint (inside A \ inside B) (inside A ∩ inside B) :=
      Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
    rw [← Finset.sum_union hd,Finset.sdiff_union_inter]
  have h1 := (L75_aux2 hn h H (inside P \ inside Q)
    (fun _ he => L74_aux6 P (Finset.mem_sdiff.mp he).1)).2
  have h2 := (L75_aux2 hn h H (inside Q \ inside P)
    (fun _ he => L74_aux6 Q (Finset.mem_sdiff.mp he).1)).1
  have h3 : (((inside P \ inside Q) ∩ inside H).card : ℝ) ≤ 8 := by exact_mod_cast hl
  have h4 : ((inside Q \ inside P).card : ℝ) ≤ 2*((b : ℝ)+1)^2 := by exact_mod_cast hg
  have h5 := hx Q P
  rw [Finset.inter_comm] at h5
  obtain ⟨_,_,_,ht,hs⟩ := L74_aux1 hn h
  have h6 : (∑ e ∈ inside P, f e) ≤ 10 * Real.log 2 + ∑ e ∈ inside Q, f e := by
    change (∑ e ∈ inside P \ inside Q, f e) ≤ _ at h1
    change _ ≤ (∑ e ∈ inside Q \ inside P, f e) at h2
    linarith only [h1,h2,hx P Q,h5,hs,Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_right h3 (by linarith only [Real.log_two_gt_d9] : 0 ≤ Real.log 2),
      mul_le_mul_of_nonneg_right h4 ht]
  rw [L74_aux4 b H P hp,L74_aux4 b H Q hq]
  have he : Real.exp (10 * Real.log 2) = 1024 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  rw [← he,← Real.exp_add]
  exact Real.exp_le_exp_of_le h6
theorem L76_aux2 (hn : cutoff ≤ n) (h : Dense n b y) {R : Block n} {P : Fam n}
    (hp : P ∈ shapes R K (b-1) r) {v w : Fin n} (hv : v ∈ R) (hw : w ∈ R)
    (h1 : ∀ U ∈ P, v ∈ U → ∀ u ∈ U, ∀ e ∈ inside H, w ∈ e → u ∉ e)
    (h2 : ∀ U ∈ P, w ∈ U → ∀ u ∈ U, ∀ e ∈ inside H, v ∈ e → u ∉ e) :
    partWeight b H P ≤ 1024 * partWeight b H ((Equiv.swap v w).finsetCongr.finsetCongr P) := by
  by_cases hc : capOK H P
  · apply L76_aux1 hn h hc
    · intro U hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_map.mp hU
      exact (Finset.card_le_card (L74_aux11 (inside H) v w V (h1 V hV) (h2 V hV))).trans (hc V hV)
    · exact L74_aux10 hp v w (inside H) 4 hc
    · obtain ⟨hs,he⟩ := L74_aux9 hp hv hw
      have ht := L75_aux3 hs v w
      rw [he] at ht
      exact ht.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
  rw [partWeight,if_neg hc]
  exact mul_nonneg (by norm_num) (L74_aux5 _ _ _)
theorem L76_aux3 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {R : Block n} (hr : R.card = M) :
    let S := shapes R K (b-1) r
    (∑ P ∈ S, partWeight b H P * Ipair H P) ≤
      powN n (52/100) * ∑ P ∈ S, partWeight b H P := by
  exact L74_aux25 hn h u hr (partWeight b H) (L74_aux5 _ _)
    (fun {_} hp {_ _} hv hw => L76_aux2 hn h hp hv hw)
theorem L76_aux4 (_b : ℕ) (H P U : Fam n) (h : ¬ Disjoint H P)
    (hs : H ∩ P ⊆ U) :
    fair (H \ P) ≤ 2 * fair H * (pwr U.card - 1) := by
  have ha : 1 ≤ (H ∩ P).card := by
    by_contra! he
    exact h (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)))
  have ht : 2 ≤ pwr (H ∩ P).card := by
    unfold pwr
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
  have hu : pwr (H ∩ P).card ≤ pwr U.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hs)
  have he : fair (H \ P) = fair H * pwr (H ∩ P).card := by
    have he' : pwr H.card = pwr (H \ P).card * pwr (H ∩ P).card := by
      unfold pwr
      rw [← pow_add,Finset.card_sdiff_add_card_inter]
    unfold fair
    rw [he']
    unfold pwr
    field_simp
  rw [he]
  have hn : 0 ≤ fair H := by unfold fair pwr; positivity
  linarith only [mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_left hu hn]
theorem L76_aux5 (b : ℕ) (H P : Fam n) :
    (∑ U ∈ exceptional b H with ¬ Disjoint (free H U) (inside P \ inside H),
      fair (free H U \ (inside P \ inside H))) ≤
    ∑ U ∈ exceptional b H, 2 * fair (free H U) * (pwr (pairs U ∩ inside P).card - 1) := by
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro U _
  split
  next hh =>
    apply L76_aux4 b _ _ _ hh
    intro e he
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1,(Finset.mem_sdiff.mp h2).1⟩
  next =>
    have he : 1 ≤ pwr (pairs U ∩ inside P).card := one_le_pow₀ (by norm_num)
    exact mul_nonneg (by unfold fair pwr; positivity) (sub_nonneg.mpr he)
theorem L76_aux6 (V U : Block n) (v : Fin n) (h : v ∉ V)
    {P : Fam n} (hV : V ∈ P) :
    (star V v).card = V.card ∧
    (pairs U ∩ star V v).card ≤ (pairs U ∩ inside P).card + 1 ∧
    (∀ e ∈ star V v, v ∈ e) := by
  have hs : pairs V ⊆ pairs (insert v V) :=
    Finset.powersetCard_mono (fun x hx => Finset.mem_insert.mpr (Or.inr hx))
  have hx (e : Block n) (he : e ∈ star V v) : v ∈ e := by
    obtain ⟨hi,hw⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp hi
    by_contra hne
    refine hw (Finset.mem_powersetCard.mpr ⟨?_,h2⟩)
    intro u hu
    rcases Finset.mem_insert.mp (h1 hu) with hh|hh
    · exact (hne (hh ▸ hu)).elim
    exact hh
  refine ⟨?_,?_,hx⟩
  · unfold star
    rw [Finset.card_sdiff_of_subset hs,pairs,pairs,Finset.card_powersetCard,
      Finset.card_powersetCard,Finset.card_insert_of_notMem h,
      Nat.choose_succ_succ V.card 1,Nat.choose_one_right]
    exact Nat.add_sub_cancel _ _
  · have h1 : pairs U ∩ star V v ⊆ (U ∩ V).image (fun x => ({v,x} : Block n)) := by
      intro e he
      obtain ⟨hu,ht⟩ := Finset.mem_inter.mp he
      obtain ⟨a,c,hac,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu).2
      have hs' := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).1
      have hu' := (Finset.mem_powersetCard.mp hu).1
      have hv := hx _ ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · have hmem := Finset.mem_insert.mp (hs' (by simp : c ∈ ({v,c} : Block n)))
        refine Finset.mem_image.mpr ⟨c,Finset.mem_inter.mpr ⟨hu' (by simp),?_⟩,rfl⟩
        exact hmem.resolve_left hac.symm
      · have hmem := Finset.mem_insert.mp (hs' (by simp : a ∈ ({a,v} : Block n)))
        refine Finset.mem_image.mpr ⟨a,Finset.mem_inter.mpr ⟨hu' (by simp),?_⟩,?_⟩
        · exact hmem.resolve_left hac
        ext x
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
    have h2 : pairs (U ∩ V) ⊆ pairs U ∩ inside P := by
      intro e he
      refine Finset.mem_inter.mpr ⟨Finset.powersetCard_mono Finset.inter_subset_left he,
        Finset.mem_biUnion.mpr ⟨V,hV,Finset.powersetCard_mono Finset.inter_subset_right he⟩⟩
    have h3 := (Finset.card_le_card h1).trans Finset.card_image_le
    have h4 := Finset.card_le_card h2
    rw [pairs,Finset.card_powersetCard] at h4
    have h5 (j : ℕ) : j ≤ j.choose 2 + 1 := by
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.choose_succ_succ j 1,Nat.choose_one_right]
        omega
    have h6 := h5 (U ∩ V).card
    omega
theorem L76_aux7 (H P : Fam n) (U V : Block n) (v : Fin n) (hv : v ∉ V)
    (hV : V ∈ P) (hc : V.card = b-1) (ht : ¬ Disjoint (free H U) (star V v)) :
    v ∈ U ∧ fair (free H U ∪ star V v) ≤
      (2 / pwr (b-1)) * fair (free H U) * pwr (pairs U ∩ inside P).card := by
  obtain ⟨h1,h2,h3⟩ := L76_aux6 V U v hv hV
  constructor
  · by_contra hn
    apply ht
    apply Finset.disjoint_left.mpr
    intro e hE he
    exact hn ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hE).1).1 (h3 e he))
  have he : fair (free H U ∪ star V v) =
      fair (free H U) * pwr (free H U ∩ star V v).card / pwr (star V v).card := by
    have hu : pwr (free H U ∪ star V v).card * pwr (free H U ∩ star V v).card =
        pwr (free H U).card * pwr (star V v).card := by
      unfold pwr
      rw [← pow_add,← pow_add,Finset.card_union_add_card_inter]
    unfold fair
    have hn (D : Fam n) : 0 < pwr D.card := by unfold pwr; positivity
    rw [one_div,one_div]
    field_simp [show ∀ D : Fam n, pwr D.card ≠ 0 from fun D => (hn D).ne']
    linarith only [hu]
  have hm : (free H U ∩ star V v).card ≤ (pairs U ∩ inside P).card + 1 := by
    refine le_trans (Finset.card_le_card ?_) h2
    exact fun e he => Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp he).1).1,(Finset.mem_inter.mp he).2⟩
  have hw : pwr (free H U ∩ star V v).card ≤ pwr (pairs U ∩ inside P).card * 2 := by
    unfold pwr
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hm
  rw [he,h1,hc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by unfold pwr;positivity)
  linarith only [mul_le_mul_of_nonneg_left hw (by unfold fair pwr; positivity :
    0 ≤ fair (free H U))]
theorem L76_aux8 (b : ℕ) (H P : Fam n) (hp : P.card ≤ n) :
    (∑ uv ∈ stars (b-1) H P, ∑ U ∈ exceptional b H with
        ¬ Disjoint (free H U) (star uv.1 uv.2), fair (free H U ∪ star uv.1 uv.2)) ≤
      ∑ U ∈ exceptional b H,
        (n * (b : ℝ)) * (2 / pwr (b-1) * fair (free H U) * pwr (pairs U ∩ inside P).card) := by
  simp only [Finset.sum_filter (s := exceptional b H)]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro U hU
  have hsize := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp
    (Finset.mem_filter.mp hU).1).1).2
  let D := (stars (b-1) H P).filter fun uv => ¬ Disjoint (free H U) (star uv.1 uv.2)
  let z := 2 / pwr (b-1) * fair (free H U) * pwr (pairs U ∩ inside P).card
  have h (uv : Block n × Fin n) (h : uv ∈ D) :
      uv ∈ P ×ˢ U ∧ fair (free H U ∪ star uv.1 uv.2) ≤ z := by
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp h
    obtain ⟨hq,hc,hv,_⟩ := Finset.mem_filter.mp hs
    have hm := (Finset.mem_product.mp hq).1
    have hg := L76_aux7 H P U uv.1 uv.2 hv hm hc ht
    exact ⟨Finset.mem_product.mpr ⟨hm,hg.1⟩,hg.2⟩
  have hd : D.card ≤ n*b := by
    refine (Finset.card_le_card (show D ⊆ P ×ˢ U from fun uv hu => (h uv hu).1)).trans ?_
    rw [Finset.card_product,hsize]
    exact Nat.mul_le_mul_right _ hp
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum (s := D) (fun uv hD => (h uv hD).2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ z by unfold z fair pwr; positivity)
  exact_mod_cast hd
theorem L76_aux9 (hn : cutoff ≤ n) (h : Dense n b y) :
    ((n : ℝ) * b) * (2 / pwr (b-1)) ≤ powN n (-82/100) := by
  obtain ⟨hn',hl,hL,_,_⟩ := L65_aux5 hn
  obtain ⟨_,hb,hp,_,_,hv⟩ := L66_aux2 hn h
  have h0 : (0 : ℝ) < n := by linarith
  have hh : 0 < L n := by linarith
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hp
  have hu := Real.log_le_log hb' hb
  rw [Real.log_mul (by norm_num) hh.ne'] at hu
  unfold powN pwr
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul h0.ne' hb'.ne',
    Real.log_div (by norm_num) (by positivity),Real.log_pow,Real.log_rpow h0,
    Nat.cast_sub hp,Nat.cast_one]
  linarith only [hl,hv,hu,Real.log_two_lt_d9,(L71_aux17 hn).2.1,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hb'.le]
theorem L76_aux10 (hn : cutoff ≤ n) :
    powN n (52/100) ≤ eps n/2 * powN n (55/100) ∧
    4 * powN n (-82/100) * powN n (56/100) ≤ eps n/2 * powN n (-1/10) := by
  obtain ⟨hn',hl,hL,_,he⟩ := L65_aux5 hn
  have h0 : (0 : ℝ) < n := by linarith
  have hh : 0 < Real.log n := by linarith
  obtain ⟨ht,_,hv⟩ := L71_aux17 hn
  have hw := pow_le_pow_right₀ hv (by decide : 1 ≤ 6)
  rw [pow_one] at hw
  have hb : 800 * Real.log n ≤ powN n (1/1000) := by linarith only [ht,hw,hL,hl]
  unfold eps
  rw [he]
  constructor
  · have hs : powN n (1/1000) * powN n (52/100) ≤ powN n (55/100) := by
      unfold powN
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le hn'.le (by norm_num)
    have ht' : 200 * Real.log n ≤ powN n (1/1000) := by linarith only [hb,hl]
    have he := (mul_le_mul_of_nonneg_right ht' (by unfold powN; positivity :
      0 ≤ powN n (52/100))).trans hs
    rw [div_div,div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [he]
  · have hs : powN n (1/1000) * (powN n (-82/100) * powN n (56/100)) ≤
        powN n (-1/10) := by
      unfold powN
      rw [← Real.rpow_add h0,← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le hn'.le (by norm_num)
    have ht' := (mul_le_mul_of_nonneg_right hb (by unfold powN; positivity :
      0 ≤ powN n (-82/100) * powN n (56/100))).trans hs
    rw [div_div,div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [ht']
theorem L76_aux11 {α β : Type} (S : Finset α) (E : Finset β)
    (w : α → ℝ) (f : β → ℝ) (X : α → β → ℝ) (A B : α → ℝ)
    (r t : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ r)
    (hw : ∀ P, 0 ≤ w P) (hf : ∀ U, 0 ≤ f U)
    (ha : ∀ P ∈ S, A P ≤ ∑ U ∈ E, 2 * f U * (X P U - 1))
    (hb : ∀ P ∈ S, B P ≤ ∑ U ∈ E, t * f U * X P U)
    (hx : ∀ U ∈ E, (∑ P ∈ S, w P * (X P U - 1)) ≤ r * ∑ P ∈ S, w P) :
    (∑ P ∈ S, w P * (A P + B P)) ≤
      4 * r * (∑ U ∈ E, f U) * (∑ P ∈ S, w P) := by
  have h1 : 0 ≤ ∑ P ∈ S, w P := Finset.sum_nonneg (fun P _ => hw P)
  let C := fun P U => 2 * f U * (X P U - 1) + t * f U * X P U
  have hc (P) (hP : P ∈ S) : w P * (A P + B P) ≤ ∑ U ∈ E, w P * C P U := by
    unfold C
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha P hP) (hb P hP)) (hw P)
  refine (Finset.sum_le_sum hc).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum _ _ (4*r),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro U hU
  have hid (P : α) : w P * C P U =
      (2+t)*f U * (w P*(X P U-1)) + (t*f U)*w P := by unfold C; ring
  simp only [hid,Finset.sum_add_distrib,← Finset.mul_sum]
  have h2 : (2+t)*r+t ≤ 4*r := by nlinarith only [hr,hr',ht,ht']
  have h3 := mul_le_mul_of_nonneg_left (hx U hU)
    (mul_nonneg (by linarith : 0 ≤ 2+t) (hf U))
  linarith only [h3,mul_le_mul_of_nonneg_right h2 (mul_nonneg (hf U) h1)]
theorem L76_aux12 {α : Type} (S : Finset α) (w I A B : α → ℝ) (P : α → Prop)
    (s t r : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hw : ∀ i, 0 ≤ w i) (hi : ∀ i, 0 ≤ I i) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hp : ∀ i, w i ≠ 0 → I i ≤ s → A i ≤ t → B i ≤ t → P i)
    (h1 : (∑ i ∈ S, w i * I i) ≤ r/2*s*(∑ i ∈ S, w i))
    (h2 : (∑ i ∈ S, w i * (A i + B i)) ≤ r/2*t*(∑ i ∈ S, w i)) :
    av S (fun i => if P i then w i else 0) ≥ (1-r) * av S w := by
  have h (i : α) : w i - (if P i then w i else 0) ≤
      w i * I i / s + w i * (A i + B i) / t := by
    have hI := div_nonneg (mul_nonneg (hw i) (hi i)) hs.le
    have hB := div_nonneg (mul_nonneg (hw i) (add_nonneg (ha i) (hb i))) ht.le
    by_cases he : w i = 0
    · simp [he]
    split
    next => linarith only [hI,hB]
    next hh =>
      by_cases hl : I i ≤ s
      · have ht' : t ≤ A i+B i := by
          by_contra! h'
          exact hh (hp i he hl (by linarith only [h',hb i]) (by linarith only [h',ha i]))
        linarith only [hI,(le_div_iff₀ ht).mpr (mul_le_mul_of_nonneg_left ht' (hw i))]
      linarith only [hB,(le_div_iff₀ hs).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hl) (hw i))]
  have he := Finset.sum_le_sum (s := S) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div] at he
  have hx := he.trans (add_le_add (div_le_div_of_nonneg_right h1 hs.le)
    (div_le_div_of_nonneg_right h2 ht.le))
  rw [mul_right_comm _ s, mul_right_comm _ t,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne'] at hx
  unfold av
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hx]
theorem L76 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r)
    (ha : Normal b H M K r) (hp : PointBound b H M K r) : Admitted b H M K r := by
  clear ha
  intro R hr
  let S := shapes R K (b-1) r
  let E := exceptional b H
  let A (P : Fam n) := ∑ U ∈ E with ¬ Disjoint (free H U) (inside P \ inside H),
    fair (free H U \ (inside P \ inside H))
  let B (P : Fam n) := ∑ uv ∈ stars (b-1) H P,
    ∑ U ∈ E with ¬ Disjoint (free H U) (star uv.1 uv.2),
      fair (free H U ∪ star uv.1 uv.2)
  let w := partWeight b H
  have h0 := (L65_aux5 hn).1
  have hn' : (0 : ℝ) < n := by linarith
  have hw := L74_aux5 b H
  have hsum : 0 ≤ ∑ P ∈ S, w P := Finset.sum_nonneg (fun P _ => hw P)
  have hE : 0 ≤ ∑ U ∈ E, fair (free H U) := Finset.sum_nonneg (fun _ _ => by unfold fair pwr; positivity)
  have hx (U : Block n) (hU : U ∈ E) :
      (∑ P ∈ S, w P * (pwr (pairs U ∩ inside P).card - 1)) ≤
      powN n (-82/100) * ∑ P ∈ S, w P := by
    by_cases he : S.Nonempty
    · have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
      have hu := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp
        (Finset.mem_filter.mp hU).1).1).2
      have hh := hp R hr U hu
      unfold normalizer av at hh
      rw [← mul_div_assoc,div_le_div_iff₀ hc hc] at hh
      exact le_of_mul_le_mul_right hh hc
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
  have hB (P : Fam n) (hP : P ∈ S) : B P ≤
      ∑ U ∈ E, ((n : ℝ) * b * (2 / pwr (b-1))) * fair (free H U) *
        pwr (pairs U ∩ inside P).card := by
    simp only [S,shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hP
    have hc : P.card ≤ n := by
      have h1 := u.params.2.1
      have hk : k+1 ≤ n := u.hk.2.1
      obtain ⟨Q,hQ⟩ := u.ne
      have he := (Finset.mem_filter.mp hQ).2.2
      have ht := hP.1.2.2.1
      omega
    refine (L76_aux8 b H P hc).trans ?_
    apply Finset.sum_le_sum
    intro U _
    exact le_of_eq (by ring)
  have hr' : powN n (-82/100) ≤ 1 := by
    unfold powN
    exact (Real.rpow_le_rpow_of_exponent_le h0.le
      (by norm_num : (-82:ℝ)/100 ≤ 0)).trans (Real.rpow_zero _).le
  have hcost := L76_aux11 S E w (fun U => fair (free H U))
    (fun P U => pwr (pairs U ∩ inside P).card) A B (powN n (-82/100))
    ((n : ℝ) * b * (2 / pwr (b-1))) (by unfold powN; positivity) hr'
    (by unfold pwr; positivity) (L76_aux9 hn h) hw (fun _ => by unfold fair pwr; positivity)
    (fun P _ => L76_aux5 b H P) hB hx
  have hn1 := (L76_aux10 hn).1
  have hn2 := (L76_aux10 hn).2
  refine L76_aux12 S w (Ipair H) A B (admB b H) (powN n (55/100)) (powN n (-1/10))
    (eps n) (by unfold powN;positivity) (by unfold powN;positivity)
    hw (fun _ => Nat.cast_nonneg _) (fun _ => Finset.sum_nonneg fun _ _ => by unfold fair pwr;positivity)
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold fair pwr;positivity)
    ?_ ?_ ?_
  · intro P hP hI hA hB
    have hc : capOK H P := by
      by_contra hh
      exact hP (if_neg hh)
    exact ⟨hc,hI,hA,hB⟩
  · exact (L76_aux3 hn h u hr).trans (mul_le_mul_of_nonneg_right hn1 hsum)
  · refine hcost.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hn2) hsum)
    exact mul_le_mul_of_nonneg_left u.hg.1.2.2 (by unfold powN; positivity)
def clean (c : ℕ) (H : Fam n) (R : Block n) :=
  (R.powersetCard c).filter fun U => Disjoint (pairs U) (inside H)
def centerB (b : ℕ) (H : Fam n) (R : Block n) :=
  ∑ V ∈ clean (b-1) H R, ∑ U ∈ ordinary b H,
    (fair (pairs V ∪ free H U) - fair (pairs V) * fair (free H U))
def domainTilt (b : ℕ) (H : Fam n) (R : Block n) (q h : ℝ) (G : Graph n) :=
  let a := (clean (b-1) H R).card / pwr (Nat.choose (b-1) 2)
  let l := h * (∑ e ∈ free H R, (1+bias b H e)/2) - q*a + q*centerB b H R
  Real.exp (h * num (free H R) (indep G) - q * num (clean (b-1) H R) (indep G) - l)
def countIn (c : ℕ) (P : Fam n) (R : Block n) :=
  num P (fun U => U.card = c ∧ U ⊆ R)
def denseTrial (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Trial n :=
  let c := b-1
  let D := retained b k y H M K
  let N := d M
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/N
  let xi := -f/N
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - (r c : ℝ)^2/(2*V) - r c*n/pwr c)
  let normal := fun i : Item n => normalizer b H K r (leftV i.1)
  { C := tokens D K c r (admB b H)
    term := fun i G => if proper G i.2 then
      min (domainTilt b H (leftV i.1) q h G) (Real.exp (powN n (1/5))) / normal i else 0
    raw := fun i => a * partWeight b H i.2 / normal i
    norm := D.card * multiplicity M c r * a
    near := fun i u => 98/100*(M : ℝ) < cores i.2 u.2
    farCost := fun i u =>
      let R := leftV i.1
      let T := leftV u.1
      let l := (R ∩ T).card
      let I := Ipair i.2 u.2
      Real.exp (I*(Real.log 2 + powN n (-45/100)) +
        xi^2*d l + q^2*nu l c +
        xi*(((inside i.2 ∩ pairs T).card : ℝ) + (inside u.2 ∩ pairs R).card) -
        q*(countIn c i.2 T + countIn c u.2 R))
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (1/5))
    cap := Real.exp (powN n (1/10)) }
def likelihood (p : Block n → ℝ) (G : Graph n) :=
  ∏ e ∈ pairs (Finset.univ : Block n), if indep G e then p e else 1-p e
def avoidMass (b : ℕ) (H W : Fam n) (p : Block n → ℝ) :=
  ∑ G ∈ allG n with (∀ U ∈ tests b H, ¬ free H U ⊆ (absent G Finset.univ ∪ W)),
    likelihood p G
def ratioAvoid (b : ℕ) (H W : Fam n) (p : Block n → ℝ) :=
  avoidMass b H W p / avoidMass b H ∅ p
def Legal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) (P : Fam n) : Prop :=
  admB b H P ∧ ∃ R : Block n, R.card = M ∧ P ∈ shapes R K (b-1) r
def Forcing (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ p : Block n → ℝ, (∀ e, |p e - 1/2| ≤ (L n)^6/n) →
  ∀ P, Legal b H M K r P →
    let W := inside P \ inside H
    let e := (r (b-1) : ℝ)*n / pwr (b-1)
    let z := -(∑ a ∈ W, penalty b H a) - e
    Real.exp (z - eps n/100) ≤ ratioAvoid b H W p ∧
    ratioAvoid b H W p ≤ Real.exp (z + eps n/100) ∧
    ∀ Q, Legal b H M K r Q →
      let U := W ∪ (inside Q \ inside H)
      ratioAvoid b H U p ≤ Real.exp (-(∑ a ∈ U, penalty b H a) - 2*e +
        bigJ (b-1) P Q * powN n (-9/10) + eps n/100)
section
open Finset Real
lemma L77_m1 (G:Graph n) (u v:Fin n) :
    indep G {u,v} ↔ ¬ G.Adj u v := by
  constructor
  · intro h
    exact h u (by simp) v (by simp)
  · intro h i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact G.loopless.irrefl _
    · exact h
    · exact fun h' => h h'.symm
    · exact G.loopless.irrefl _
lemma L77_m2 (G J:Graph n)
    (h: absent G univ = absent J univ) : G = J := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases hxy: x = y
  · subst y
    exact iff_of_false (G.loopless.irrefl x) (J.loopless.irrefl x)
  have he: ({x,y} : Block n)∈pairs univ :=
    mem_powersetCard.mpr ⟨Finset.subset_univ _, card_pair hxy⟩
  have hm: ({x,y} : Block n)∈absent G univ ↔
      ({x,y} : Block n)∈absent J univ:= by rw [h]
  simpa only [absent, mem_filter, he, true_and, L77_m1,
    not_iff_not] using hm
lemma L77_m3 (R:Fam n) (hr:R⊆pairs univ) :
    ∃ G:Graph n, absent G univ = R := by
  let G:Graph n:= {
    Adj:= fun x y => x≠y ∧ ({x,y} : Block n)∉R
    symm := by
      constructor
      intro a b h
      refine ⟨Ne.symm h.1, ?_⟩
      rw [pair_comm]
      exact h.2
    loopless := by
      constructor
      exact fun _ h => h.1 rfl }
  refine ⟨G, ?_⟩
  ext e
  by_cases he: e∈pairs (univ:Block n)
  · obtain ⟨x,y,hxy,rfl⟩:= card_eq_two.mp (mem_powersetCard.mp he).2
    rw [absent, mem_filter, L77_m1]
    change (_ ∧ ¬ (x≠y ∧ ({x,y} : Block n)∉R)) ↔ _
    exact ⟨fun h => Classical.byContradiction fun h' => h.2 ⟨hxy,h'⟩, fun h => ⟨he,fun h' => h'.2 h⟩⟩
  · exact iff_of_false (fun ha => he (mem_filter.mp ha).1) (fun ha => he (hr ha))
lemma L77_m4 (p:Block n → ℝ) (G:Graph n) :
    let q:= fun e => if e∈pairs (univ:Block n) then p e else 0
    let R:= absent G univ
    likelihood p G = allOn q R * ∏ e∈univ \ R, (1-q e) := by
  let V:= pairs (univ:Block n)
  let q:= fun e => if e∈V then p e else 0
  have ha: likelihood p G =
      ∏ e:Block n, if e∈absent G univ then q e else 1-q e := by
    calc
      likelihood p G =
          ∏ e∈V, if e∈absent G univ then q e else 1-q e := by
        apply prod_congr rfl
        intro e he
        simp only [absent, mem_filter, q, V] at *
        simp only [he, if_true, true_and]
      _ = _ := by
        apply prod_subset (Finset.subset_univ _)
        intro e _ he
        have hne: e∉absent G univ:= fun h => he (mem_filter.mp h).1
        simp [hne, q, he]
  rw [ha, prod_ite, filter_notMem_eq_sdiff, filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.subset_univ _)]
  rfl
lemma L77_m5 (p:Block n → ℝ) (C:Fam n → Prop) :
    (∑ G∈allG n with C (absent G univ), likelihood p G) =
      probBits (fun e => if e∈pairs (univ:Block n) then p e else 0) C := by
  let V:= pairs (univ:Block n)
  let q:= fun e => if e∈V then p e else 0
  let T:= (univ:Finset (Fam n)).filter C
  let w:= fun R:Fam n => allOn q R * ∏ e∈univ \ R, (1-q e)
  calc
    _ = ∑ R∈T with R⊆V, w R := by
      refine sum_bij (fun G _ => absent G univ) ?_ ?_ ?_ ?_
      · intro G hG
        exact mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩,
           filter_subset _ _⟩
      · exact fun G _ J _ h => L77_m2 G J h
      · intro R hR
        obtain ⟨hT,hV⟩:= mem_filter.mp hR
        obtain ⟨G,hG⟩:= L77_m3 R hV
        refine ⟨G, mem_filter.mpr ⟨mem_univ _, ?_⟩, hG⟩
        rw [hG]
        exact (mem_filter.mp hT).2
      · exact fun G _ => L77_m4 p G
    _ = ∑ R∈T, w R := by
      apply sum_subset (filter_subset _ _)
      intro R hR hn
      have hns: ¬ R⊆V:= fun h => hn (mem_filter.mpr ⟨hR,h⟩)
      simp only [Finset.subset_iff] at hns
      push Not at hns
      obtain ⟨a,ha,hv⟩:= hns
      have hz: allOn q R = 0:= prod_eq_zero ha (if_neg hv)
      simp [w, hz]
    _ = probBits q C := by
      unfold probBits
      dsimp only [T,w]
      congr!
lemma L77_m6 (b:ℕ) (H W:Fam n) (p:Block n → ℝ) :
    avoidMass b H W p =
      probBits (fun e => if e∈pairs (univ:Block n) then p e else 0)
        (fun R => ∀ U∈tests b H, ¬ (free H U \ W)⊆R) := by
  unfold avoidMass
  refine Eq.trans ?_ ((L77_m5 p (fun R => ∀ U∈tests b H,
    ¬ free H U⊆(R∪W))).trans ?_)
  · apply sum_congr _ (fun _ _ => rfl)
    ext G
    simp only [mem_filter]
  congr 1
  funext R
  apply propext
  have h: ∀ E:Fam n, E⊆R∪W ↔ E \ W⊆R := by
    intro E
    constructor
    · intro he a ha
      obtain ⟨ha,hw⟩:= Finset.mem_sdiff.mp ha
      exact (mem_union.mp (he ha)).resolve_right hw
    · intro he a ha
      by_cases hw: a∈W
      · exact mem_union.mpr (Or.inr hw)
      · exact mem_union.mpr (Or.inl (he (Finset.mem_sdiff.mpr ⟨ha,hw⟩)))
  simp only [h]
lemma L77_m7 (he: (fibers b H).Nonempty) (U:Block n) (ht:U∈tests b H) :
    (free H U).Nonempty := by
  obtain ⟨G,hG⟩:= he
  simp only [fibers, fiber, mem_filter, mem_univ, true_and] at hG
  have hg: family b G = H:= hG
  obtain ⟨hu,hn⟩:= Finset.mem_sdiff.mp ht
  by_contra hnempty
  apply hn
  rw [← hg]
  refine mem_filter.mpr
    ⟨mem_univ _, (mem_powersetCard.mp hu).2, ?_⟩
  intro a ha z hz
  by_cases h: a = z
  · subst z
    exact G.loopless.irrefl a
  have hp: ({a,z} : Block n)∈pairs U :=
    mem_powersetCard.mpr ⟨by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ha
      · rw [mem_singleton.mp hi]
        exact hz, card_pair h⟩
  have hi: ({a,z} : Block n)∈inside H := by
    by_contra hnot
    exact hnempty ⟨_, Finset.mem_sdiff.mpr ⟨hp,hnot⟩⟩
  obtain ⟨V,hv,hpV⟩:= mem_biUnion.mp hi
  rw [← hg] at hv
  have hV: indep G V:= (mem_filter.mp hv).2.2
  have hs: ({a,z} : Block n)⊆V:= (mem_powersetCard.mp hpV).1
  exact hV a (hs (by simp)) z (hs (by simp))
lemma L77_m8 {α:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (R:Finset α) :
    0 ≤ allOn p R*(∏ e∈univ \ R, (1-p e)) :=
  mul_nonneg (prod_nonneg fun e _ => (hp e).1)
    (prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
lemma L77_m9 {α:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (C:Finset α → Prop)
    (hc:C ∅) : 0 < probBits p C := by
  apply sum_pos' (fun R _ => L77_m8 hp R)
  refine ⟨∅, mem_filter.mpr ⟨mem_univ _,hc⟩, ?_⟩
  apply mul_pos
  · simp [allOn]
  · exact prod_pos fun e _ => sub_pos.mpr (hp e).2
lemma L77_m10 {α:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) {C T:Finset α → Prop}
    (h: ∀ R, C R → T R) : probBits p C ≤ probBits p T := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro R hr
    exact mem_filter.mpr ⟨mem_univ _, h R (mem_filter.mp hr).2⟩
  · exact fun R _ _ => L77_m8 hp R
lemma L77_m11 {α:Type} [Fintype α] (p:α → ℝ)
    (C:Finset α → Prop) (U:Finset α) :
    probBits p (fun R => C R ∧ ¬ U⊆R) +
      probBits p (fun R => U⊆R ∧ C R) = probBits p C := by
  unfold probBits
  rw [add_comm]
  simpa only [filter_filter, and_comm] using
    sum_filter_add_sum_filter_not (univ.filter C)
      (fun R => U⊆R) (fun R => allOn p R*(∏ e∈univ \ R, (1-p e)))
lemma L77_m12 {x u:ℝ} (hx: 0 ≤ x) (hxu: x ≤ u) (hu: u≤1/2) :
    -x-2*u^2 ≤ log (1-x) ∧ log (1-x)≤-x := by
  have hp: 0 < 1-x:= by linarith
  constructor
  · have h:= log_le_sub_one_of_pos (show 0 < (1-x)⁻¹ by positivity)
    rw [log_inv, ← one_div] at h
    have h': 1/(1-x)≤1+x+2*x^2 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1-2*x by linarith)]
    nlinarith
  · linarith [log_le_sub_one_of_pos hp]
lemma L77_m13 {c a b u:ℝ} (hc: 0 < c) (ha: 0 ≤ a)
    (hb: b+a = c) (hl: a/c ≤ u) (hu: u≤1/2) :
    0 < b ∧
    -(a/c)-2*u^2 ≤ log b-log c ∧
    log b-log c≤-(a/c) := by
  have hx:= div_nonneg ha hc.le
  have heq: b/c = 1-a/c := by
    apply (div_eq_iff hc.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
    linarith
  have hp: 0 < b := by
    have h₁: a/c < 1:= by linarith
    have h₂:= (div_lt_iff₀ hc).mp h₁
    linarith
  refine ⟨hp, ?_⟩
  rw [← log_div hp.ne' hc.ne', heq]
  exact L77_m12 hx hl hu
lemma L77_m14 {α:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (hloss:BitLoss)
    {m:ℕ} (E:Fin m → Finset α) (he: ∀ i, (E i).Nonempty)
    (U:Finset α) (hu: allOn p U≤1/2) (D:Finset (Fin m))
    (hd: ∀ i∈D, ¬ Disjoint (E i) U) :
    let u:= allOn p U
    let N:= univ.filter fun i => ¬ Disjoint (E i) U
    let q:= fun i => allOn p (E i \ U)
    let r:= ∑ i∈D, q i
    let s:= ∑ i∈N \ D, q i
    let loss:= ∑ i∈D, q i *
      (∑ j∈univ with j≠i ∧ ¬ Disjoint (E j) (U∪E i),
        allOn p (E j \ (U∪E i)))
    let cov:= ∑ i∈D, (allOn p (U∪E i)-u*allOn p (E i))
    let err₁:= 2*u^2+10*u*(s+r^2+loss)
    let C:= probBits p (avoids E)
    let B:= probBits p (fun R => avoids E R ∧ ¬ U⊆R)
    let t:= log B-log C
    |t-(-u+cov)| ≤ err₁ := by
  intro u N q r s loss cov err₁ C B t
  have hc: 0 < C := by
    apply L77_m9 hp
    intro i h
    obtain ⟨e,he'⟩:= he i
    exact notMem_empty e (h he')
  let A:= probBits p (fun R => U⊆R ∧ avoids E R)
  have ha: 0≤A:= sum_nonneg fun _ _ => L77_m8 hp _
  have heq:B+A = C:= L77_m11 p (avoids E) U
  have hl: 0 ≤ u-A/C ∧ u-A/C ≤ u*(r+s) ∧
      |u-A/C-cov|≤10*u*(s+r^2+loss) :=
    hloss α p hp m E he U D hd
  obtain ⟨h₁,_,h₃⟩:= hl
  obtain ⟨_,ht₁,ht₂⟩:= L77_m13 hc ha heq (sub_nonneg.mp h₁) hu
  change -(A/C)-2*u^2 ≤ t at ht₁
  change t≤-(A/C) at ht₂
  obtain ⟨h₄,h₅⟩:= abs_le.mp h₃
  unfold err₁
  apply abs_le.mpr
  constructor <;> linarith only [ht₁,ht₂,h₄,h₅,sq_nonneg u]
lemma L77_m15 {x:ℝ} (hx: 0 ≤ x) (hx': x≤1/2)
    (m:ℕ) (hm: (m:ℝ)*x≤1/2) :
    1-m*x≤(1-x)^m ∧ (1+x)^m≤1+2*m*x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at hm ⊢
    obtain ⟨hl,hu⟩:= ih (by linarith)
    rw [pow_succ, pow_succ]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (show 0≤1-x by linarith))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:= ℝ) m) (sq_nonneg x)]
    · refine (mul_le_mul_of_nonneg_right hu (show 0≤1+x by linarith)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hm hx, sq_nonneg x]
lemma L77_m16 (p:Block n → ℝ) (F:Fam n) {x:ℝ} (hx: 0 ≤ x)
    (hx': x≤1/2) (hm: (F.card:ℝ)*x≤1/2)
    (hp: ∀ a∈F, |p a-1/2| ≤ x/2) :
    |allOn p F-fair F|≤(2*(F.card:ℝ)*x)*fair F := by
  have hp' (a) (ha: a∈F) : 1-x≤2*p a ∧ 2*p a≤1+x := by
    obtain ⟨hl,hu⟩:= abs_le.mp (hp a ha)
    constructor <;> linarith
  have h₁: (∏ _a∈F, (1-x))≤∏ a∈F, 2*p a :=
    prod_le_prod (fun _ _ => by linarith) fun a ha => (hp' a ha).1
  have h₂: (∏ a∈F, 2*p a)≤∏ _a∈F, (1+x) :=
    prod_le_prod (fun a ha => by linarith [(hp' a ha).1]) fun a ha => (hp' a ha).2
  rw [prod_const, prod_mul_distrib, prod_const] at h₁
  rw [prod_mul_distrib, prod_const, prod_const] at h₂
  obtain ⟨hl,hu⟩:= L77_m15 hx hx' F.card hm
  have h₃:= hl.trans h₁
  have h₄:= h₂.trans hu
  have hd: 0 < (2:ℝ)^F.card:= by positivity
  have hnn: 0≤(F.card:ℝ)*x:= by positivity
  unfold allOn fair pwr
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith
lemma L77_m17 {α β:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (hloss:BitLoss)
    (S:Finset β) (E:β → Finset α)
    (he: ∀ i∈S, (E i).Nonempty) (U:Finset α) :
    let C:= fun R => ∀ i∈S, ¬ E i⊆R
    probBits p (fun R => U⊆R ∧ C R) ≤ allOn p U*probBits p C := by
  intro C
  let f:= S.equivFin
  let B:= fun i => E (f.symm i).val
  have hb: ∀ i, (B i).Nonempty:= fun i => he _ (f.symm i).property
  have hc:C = avoids B := by
    funext R
    apply propext
    constructor
    · exact fun h i => h _ (f.symm i).property
    · intro h i hi
      have h':= h (f ⟨i,hi⟩)
      simpa only [B, Equiv.symm_apply_apply] using h'
  rw [hc]
  have hpos: 0 < probBits p (avoids B) := by
    apply L77_m9 hp
    intro i hs
    obtain ⟨j,hj⟩:= hb i
    exact notMem_empty j (hs hj)
  have h:= (hloss α p hp _ B hb U ∅ (by simp)).1
  exact (div_le_iff₀ hpos).mp (sub_nonneg.mp h)
lemma L77_m18 {α β:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (C:Finset α → Prop)
    (A:Finset β) (T:β → Finset α) :
    probBits p C ≤ probBits p (fun R => C R ∧ ∀ i∈A, ¬ T i⊆R) +
      ∑ i∈A, probBits p (fun R => T i⊆R ∧ C R) := by
  unfold probBits
  simp only [sum_filter]
  rw [sum_comm (s:= A), ← sum_add_distrib]
  apply sum_le_sum
  intro R _
  let w:= allOn p R*(∏ e∈univ \ R, (1-p e))
  have hw: 0 ≤ w:= L77_m8 hp R
  let f:= fun i => if T i⊆R ∧ C R then w else 0
  have hf: ∀ i∈A, 0 ≤ f i := by
    intro i _
    unfold f
    split
    · exact hw
    · exact le_rfl
  have hs:= sum_nonneg hf
  change (if C R then w else 0) ≤
    (if C R ∧ ∀ i∈A, ¬ T i⊆R then w else 0) + ∑ i∈A, f i
  by_cases hc:C R
  · rw [if_pos hc]
    by_cases ht: ∀ i∈A, ¬ T i⊆R
    · rw [if_pos ⟨hc,ht⟩]
      linarith
    · rw [if_neg (fun h => ht h.2), zero_add]
      push Not at ht
      obtain ⟨i,hi,hit⟩:= ht
      have h:= single_le_sum hf hi
      rw [show f i = w from if_pos ⟨hit,hc⟩] at h
      exact h
  · rw [if_neg hc, if_neg (fun h => hc h.1), zero_add]
    exact hs
lemma L77_m19 {α β γ:Type} [Fintype α] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (hloss:BitLoss)
    (S:Finset β) (E:β → Finset α)
    (he: ∀ i∈S, (E i).Nonempty)
    (A:Finset γ) (T:γ → Finset α) {s:ℝ}
    (hs: (∑ i∈A, allOn p (T i)) ≤ s) (hs': s≤1/2) :
    let C:= fun R => ∀ i∈S, ¬ E i⊆R
    exp (-2*s)*probBits p C ≤
      probBits p (fun R => C R ∧ ∀ i∈A, ¬ T i⊆R) := by
  intro C
  have hc: 0 ≤ probBits p C:= sum_nonneg fun _ _ => L77_m8 hp _
  have hn: 0 ≤ s:= (sum_nonneg (s:= A) (f:= fun i => allOn p (T i))
    (fun i _ => prod_nonneg fun a _ => (hp a).1)).trans hs
  have hl: exp (-2*s)≤1-s := by
    have hl':= (L77_m12 hn le_rfl hs').1
    apply (le_log_iff_exp_le (show 0 < 1-s by linarith)).mp
    nlinarith only [hl',hs',hn]
  have hbound: (∑ i∈A, probBits p (fun R => T i⊆R ∧ C R)) ≤
      (∑ i∈A, allOn p (T i))*probBits p C := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => L77_m17 hp hloss S E he (T i)
  have h:= hbound.trans (mul_le_mul_of_nonneg_right hs hc)
  refine (mul_le_mul_of_nonneg_right hl hc).trans ?_
  linarith only [L77_m18 hp C A T,h]
lemma L77_m20 (b:ℕ) (H:Fam n) {U:Block n} (hu:U∈tests b H)
    (W:Fam n) :
    (free H U \ W)⊆pairs univ ∧
    ((free H U \ W).card:ℝ)≤4*(b:ℝ)^2 := by
  have hsub: free H U \ W⊆pairs U :=
    fun _ h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  have hcard:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2
  constructor
  · intro e he
    exact mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(mem_powersetCard.mp (hsub he)).2⟩
  · have hc:= card_le_card hsub
    rw [pairs, card_powersetCard, hcard] at hc
    have hb: ((free H U \ W).card:ℝ)≤(b:ℝ)^2 := by
      exact_mod_cast (hc.trans (Nat.choose_le_pow b 2))
    linarith [sq_nonneg (b:ℝ)]
lemma L77_m21 {α β:Type} [DecidableEq α] (A:Finset α) (I:Finset β)
    (E:β → Finset α) (v:β → ℝ) :
    (∑ e∈A, ∑ i∈I with e∈E i, v i) =
      ∑ i∈I, ((A∩E i).card:ℝ)*v i := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
lemma L77_m22 (b:ℕ) (H W:Fam n) :
    (∑ e∈W, penalty b H e) =
      (∑ e∈W, localTheta b H e)*(1-(d b-1)*theta n b) +
      W.card*(theta n b)^2/2 := by
  simp only [penalty, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  ring
lemma L77_m23 {β:Type} (S:Finset β)
    (P:β → Prop) (f:β → ℝ) :
    let g:= fun j:Fin S.card => (S.equivFin.symm j).val
    (∑ j:Fin S.card with P (g j), f (g j)) = ∑ i∈S with P i, f i := by
  intro g
  refine sum_bij (fun j _ => g j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_filter.mpr ⟨(S.equivFin.symm j).property,(mem_filter.mp hj).2⟩
  · intro j _ k _ hjk
    exact S.equivFin.symm.injective (Subtype.ext hjk)
  · intro i hi
    obtain ⟨hi,hp⟩:= mem_filter.mp hi
    have heq: g (S.equivFin ⟨i,hi⟩) = i:= by simp [g]
    refine ⟨S.equivFin ⟨i,hi⟩, mem_filter.mpr ⟨mem_univ _,?_⟩, heq⟩
    rw [heq]
    exact hp
lemma L77_m24 {α β:Type} (S:Finset β) (E:β → Finset α) :
    (fun R => ∀ i∈S, ¬ E i⊆R) =
      avoids (fun j:Fin S.card => E (S.equivFin.symm j).val) := by
  funext R
  apply propext
  constructor
  · exact fun h i => h _ (S.equivFin.symm i).property
  · intro h i hi
    have h':= h (S.equivFin ⟨i,hi⟩)
    simpa only [Equiv.symm_apply_apply] using h'
lemma L77_m25 {α β:Type} [Fintype α] [DecidableEq β] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (hloss:BitLoss)
    (S:Finset β) (E:β → Finset α) (he: ∀ i∈S, (E i).Nonempty)
    (U:Finset α) (hu: allOn p U≤1/2) (sel:β → Prop)
    (hd: ∀ i∈S, sel i → ¬ Disjoint (E i) U) :
    let u:= allOn p U
    let q:= fun i => allOn p (E i \ U)
    let r:= ∑ i∈S with sel i, q i
    let s:= ∑ i∈S with ¬ Disjoint (E i) U ∧ ¬ sel i, q i
    let Ls:= ∑ i∈S with sel i, q i *
      (∑ j∈S with j≠i ∧ ¬ Disjoint (E j) (U∪E i),
        allOn p (E j \ (U∪E i)))
    let cov:= ∑ i∈S with sel i, (allOn p (U∪E i)-u*allOn p (E i))
    let C:= fun R => ∀ i∈S, ¬ E i⊆R
    let t:= log (probBits p (fun R => C R ∧ ¬ U⊆R))-log (probBits p C)
    |t-(-u+cov)|≤2*u^2+10*u*(s+r^2+Ls) := by
  intro u q r s Ls cov C t
  let g:= fun j:Fin S.card => (S.equivFin.symm j).val
  have hg (j) : g j∈S:= (S.equivFin.symm j).property
  have hgi:Function.Injective g :=
    fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)
  let F:= fun i => E (g i)
  let D:= univ.filter fun i => sel (g i)
  let N:= univ.filter fun i => ¬ Disjoint (F i) U
  have hr: (∑ i∈D, allOn p (F i \ U)) = r:= L77_m23 S sel q
  have hs: (∑ i∈N \ D, allOn p (F i \ U)) = s := by
    have hn:N \ D = univ.filter (fun i => ¬ Disjoint (E (g i)) U ∧ ¬ sel (g i)) := by
      ext i
      simp [N,D,F]
    rw [hn]
    convert L77_m23 S (fun i => ¬ Disjoint (E i) U ∧ ¬ sel i) q using 1 <;> congr!
  let K:= fun i => ∑ j∈S with j≠i ∧ ¬ Disjoint (E j) (U∪E i),
        allOn p (E j \ (U∪E i))
  have hK (i) : (∑ j∈univ with j≠i ∧ ¬ Disjoint (F j) (U∪F i),
        allOn p (F j \ (U∪F i))) = K (g i) := by
    have hh:= L77_m23 S (fun j => j≠g i ∧ ¬ Disjoint (E j) (U∪F i))
      (fun j => allOn p (E j \ (U∪F i)))
    have hh': (∑ j∈univ with g j≠g i ∧ ¬ Disjoint (F j) (U∪F i),
        allOn p (F j \ (U∪F i))) = K (g i) := by
      convert hh using 1 <;> congr!
    simpa only [Ne, hgi.eq_iff] using hh'
  have hls: (∑ i∈D, allOn p (F i \ U) *
      (∑ j∈univ with j≠i ∧ ¬ Disjoint (F j) (U∪F i),
        allOn p (F j \ (U∪F i)))) = Ls := by
    simp_rw [hK]
    exact L77_m23 S sel (fun i => q i*K i)
  have hcov: (∑ i∈D, (allOn p (U∪F i)-allOn p U*allOn p (F i))) = cov :=
    L77_m23 S sel (fun i => allOn p (U∪E i)-u*allOn p (E i))
  have hd': ∀ i∈D, ¬ Disjoint (F i) U :=
    fun i hi => hd _ (hg i) (mem_filter.mp hi).2
  have hc:C = avoids F:= L77_m24 S E
  unfold t
  rw [hc, ← hr, ← hs, ← hls, ← hcov]
  exact L77_m14 hp hloss F (fun i => he _ (hg i)) U hu D hd'
lemma L77_m26 {β:Type} [DecidableEq β] (J:Finset β)
    (z:β → ℝ) (c:β → β → ℝ) (cs: ∀ i j, c i j = c j i)
    (c0: ∀ i, c i i = 0) (i:β) (hi: i∉J) :
    let V:= fun A:Finset β => (∑ j∈A, z j)+(∑ j∈A, ∑ k∈A, c j k)/2
    V (insert i J)-V J = z i + ∑ j∈J, c i j := by
  intro V
  unfold V
  rw [sum_insert hi, sum_insert hi, sum_insert hi, c0]
  have heq: (∑ j∈J, ∑ k∈insert i J, c j k) =
      (∑ j∈J, c i j) + ∑ j∈J, ∑ k∈J, c j k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [sum_insert hi, cs j i]
  rw [heq]
  ring
lemma L77_m27 {β:Type} [DecidableEq β] (A:Finset β)
    (f V:Finset β → ℝ) (w:β → ℝ)
    (hs: ∀ i∈A, ∀ J⊆A, i∉J →
      |(f (insert i J)-f J)-(V (insert i J)-V J)| ≤ w i) :
    |(f A-f ∅)-(V A-V ∅)|≤∑ i∈A, w i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h₁:= hs i (by simp) A (Finset.subset_insert _ _) hi
    have h₂:= ih (fun j hj J hJ hn => hs j (mem_insert_of_mem hj) J
      (fun _ hk => mem_insert_of_mem (hJ hk)) hn)
    rw [sum_insert hi, show f (insert i A)-f ∅ - (V (insert i A)-V ∅) =
      (f (insert i A)-f A-(V (insert i A)-V A)) +
      (f A-f ∅ - (V A-V ∅)) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
lemma L77_m28 {x y z d a:ℝ} (hy: 0 < y) (hz: 0 < z)
    (hle: x ≤ z) (he: |log z-log y-d| ≤ a) :
    x/y ≤ exp (d+a) ∧
    ∀ t, exp t*z ≤ x → exp (d-a+t) ≤ x/y := by
  obtain ⟨hl,hr⟩:= abs_le.mp he
  have heq: z/y = exp (log z-log y) := by
    rw [exp_sub,exp_log hz,exp_log hy]
  constructor
  · apply (div_le_div_of_nonneg_right hle hy.le).trans
    rw [heq,exp_le_exp]
    linarith
  · intro t ht
    refine le_trans ?_ (div_le_div_of_nonneg_right ht hy.le)
    rw [mul_div_assoc,heq,← exp_add,exp_le_exp]
    linarith
lemma L77_m29 (V R:Block n) (b:ℕ) (hr:R⊆V) (hb:R.card ≤ b) :
    ((V.powersetCard b).filter fun U => R⊆U).card =
      (V.card-R.card).choose (b-R.card) := by
  rw [← card_sdiff_of_subset hr, ← card_powersetCard]
  refine card_bij (fun U _ => U \ R) ?_ ?_ ?_
  · intro U hu
    obtain ⟨hu,hs⟩:= mem_filter.mp hu
    obtain ⟨hv,hc⟩:= mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hv (fun _ h => h),
      by rw [card_sdiff_of_subset hs,hc]⟩
  · intro U hu T ht heq
    calc
      U = U \ R∪R:= (sdiff_union_of_subset (mem_filter.mp hu).2).symm
      _ = T \ R∪R:= by rw [heq]
      _ = T:= sdiff_union_of_subset (mem_filter.mp ht).2
  · intro U hu
    obtain ⟨hs,hc⟩:= mem_powersetCard.mp hu
    have hd:Disjoint U R:= Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (hs h)).2
    refine ⟨U∪R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      Finset.subset_union_right⟩, ?_⟩
    · intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact (Finset.mem_sdiff.mp (hs ha)).1
      · exact hr ha
    · rw [card_union_of_disjoint hd,hc]
      omega
    · ext a
      constructor
      · intro ha
        obtain ⟨ha,hn⟩:= Finset.mem_sdiff.mp ha
        exact (mem_union.mp ha).resolve_right hn
      · intro ha
        exact Finset.mem_sdiff.mpr
          ⟨mem_union.mpr (Or.inl ha),Finset.disjoint_left.mp hd ha⟩
lemma L77_m30 {e:Block n} (he: e.card = 2) (hb: 2 ≤ b) :
    let S:= ((univ:Block n).powersetCard b).filter fun U => e⊆U
    (S.card:ℝ)*(2:ℝ)^(-d b) = theta n b := by
  intro S
  have hs:S.card = (n-2).choose (b-2) := by
    unfold S
    rw [L77_m29 _ _ _ (Finset.subset_univ _) (by omega), card_univ,
      Fintype.card_fin,he]
  have h2: 2 ≤ n := by
    have hle:= card_le_card (Finset.subset_univ e)
    rw [card_univ,Fintype.card_fin,he] at hle
    exact hle
  have hpos: 0 < d n:= by unfold d; exact_mod_cast Nat.choose_pos h2
  have heq: (n.choose b:ℝ)*d b = d n*((n-2).choose (b-2):ℝ) := by
    unfold d
    exact_mod_cast Nat.choose_mul (n:= n) hb
  rw [theta,nu,hs]
  symm
  apply (div_eq_iff hpos.ne').mpr
  calc
    _ = ((n.choose b:ℝ)*d b)*(2:ℝ)^(-d b):= by ring
    _ = _:= by rw [heq]; ring
lemma L77_m31 {U:Block n} (hu:U.card = b) (H:Fam n) :
    fair (free H U) = (2:ℝ)^(pairs U∩inside H).card*(2:ℝ)^(-d b) := by
  have hc:= card_sdiff_add_card_inter (pairs U) (inside H)
  have hcard: (pairs U).card = b.choose 2:= by rw [pairs,card_powersetCard,hu]
  rw [hcard] at hc
  unfold fair free pwr d
  rw [rpow_neg zero_le_two,rpow_natCast,← hc,pow_add]
  field_simp
lemma L77_m32 (H:Fam n) (e:Block n) (he: e.card = 2) (hf: e∉inside H)
    (b:ℕ) :
    let S:= ((univ:Block n).powersetCard b).filter fun U => e⊆U
    localTheta b H e =
      ∑ U∈S, if U∈ordinary b H then fair (free H U) else 0 := by
  intro S
  unfold localTheta
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext U
  constructor
  · intro hu
    obtain ⟨ho,hfree⟩:= mem_filter.mp hu
    have ht:= (Finset.mem_sdiff.mp ho).1
    have hp:= (Finset.mem_sdiff.mp hfree).1
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,
        (mem_powersetCard.mp hp).1⟩,ho⟩
  · intro hu
    obtain ⟨hs,ho⟩:= mem_filter.mp hu
    have hsub: e⊆U:= (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨ho,Finset.mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨hsub,he⟩,hf⟩⟩
lemma L77_m33 (H:Fam n) (b:ℕ) {U:Block n} (hu:U.card = b)
    (ht:U∈tests b H) :
    let w:= (2:ℝ)^(-d b)
    let v:= if U∈ordinary b H then fair (free H U) else 0
    0 ≤ v ∧ v≤2*w ∧ |v-w|≤((inside H∩pairs U).card:ℝ)*w := by
  intro w v
  have hw: 0 ≤ w:= (rpow_pos_of_pos zero_lt_two _).le
  rw [Finset.inter_comm (inside H)]
  by_cases ho:U∈ordinary b H
  · have hsmall: ¬ 2≤(pairs U∩inside H).card:= fun h =>
      (Finset.mem_sdiff.mp ho).2 (mem_filter.mpr ⟨ht,h⟩)
    have hv: v = (2:ℝ)^(pairs U∩inside H).card*w := by
      unfold v
      rw [if_pos ho]
      exact L77_m31 hu H
    rw [hv]
    rcases show (pairs U∩inside H).card = 0 ∨ (pairs U∩inside H).card = 1
        from by omega with hc | hc
    · rw [hc, pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_self, abs_zero]
      exact ⟨hw,by linarith,le_rfl⟩
    · rw [hc, pow_one, Nat.cast_one, one_mul, abs_of_nonneg (by linarith: 0≤2*w-w)]
      exact ⟨by linarith,le_rfl, by linarith⟩
  · have hlarge: 2≤(pairs U∩inside H).card := by
      by_contra hs
      exact ho (Finset.mem_sdiff.mpr ⟨ht,fun he => hs (mem_filter.mp he).2⟩)
    have hc: (2:ℝ)≤(pairs U∩inside H).card:= by exact_mod_cast hlarge
    have hv: v = 0:= if_neg ho
    rw [hv,zero_sub,abs_neg,abs_of_nonneg hw]
    exact ⟨le_rfl, by linarith,
      by linarith only [hw,mul_le_mul_of_nonneg_right hc hw]⟩
lemma L77_m34 (H:Fam n) (e:Block n) (he: e.card = 2) (hf: e∉inside H)
    (hb: 2 ≤ b) :
    let w:= (2:ℝ)^(-d b)
    let S:= ((univ:Block n).powersetCard b).filter fun U => e⊆U
    0 ≤ localTheta b H e ∧ localTheta b H e≤2*theta n b ∧
      |localTheta b H e-theta n b| ≤
        ∑ a∈inside H, ∑ U∈S with a∈pairs U, w := by
  intro w S
  let v:= fun U => if U∈ordinary b H then fair (free H U) else 0
  have hh (U) (hu:U∈S) :
      0 ≤ v U ∧ v U≤2*w ∧ |v U-w|≤((inside H∩pairs U).card:ℝ)*w := by
    obtain ⟨hs,hsub⟩:= mem_filter.mp hu
    have hnot:U∉H := by
      intro hm
      exact hf (mem_biUnion.mpr ⟨U,hm,mem_powersetCard.mpr ⟨hsub,he⟩⟩)
    exact L77_m33 H b (mem_powersetCard.mp hs).2 (Finset.mem_sdiff.mpr ⟨hs,hnot⟩)
  have heq: localTheta b H e = ∑ U∈S, v U:= L77_m32 H e he hf b
  have hθ: theta n b = ∑ _U∈S, w := by
    rw [sum_const,nsmul_eq_mul]
    exact (L77_m30 he hb).symm
  rw [heq,hθ,mul_sum,← sum_sub_distrib]
  refine ⟨sum_nonneg fun i hi => (hh i hi).1,
    sum_le_sum fun i hi => (hh i hi).2.1,?_⟩
  rw [L77_m21 (inside H) S pairs (fun _ => w)]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (hh i hi).2.2)
lemma L77_m35 (H W:Fam n) (hb: 2 ≤ b)
    (hw: ∀ e∈W, e.card = 2 ∧ e∉inside H) :
    (∑ e∈W, localTheta b H e)≤W.card*(2*theta n b) := by
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun e he =>
    (L77_m34 H e (hw e he).1 (hw e he).2 hb).2.1
lemma L77_m36 (b:ℕ) {e a:Block n} (he: e.card = 2) (ha: a.card = 2)
    (hne: e≠a) (hb: 4 ≤ b) :
    let S:= ((univ:Block n).powersetCard b).filter fun U => e⊆U
    (S.filter fun U => a∈pairs U).card =
      if ¬ Disjoint a e then (n-3).choose (b-3) else (n-4).choose (b-4) := by
  intro S
  have hfilter: (S.filter fun U => a∈pairs U) =
      ((univ:Block n).powersetCard b).filter fun U => a∪e⊆U := by
    ext U
    simp only [S, mem_filter, pairs, mem_powersetCard, ha, and_true]
    simp only [Finset.union_subset_iff,and_assoc,and_left_comm,and_comm]
  have hc:= card_union_add_card_inter a e
  have hl: (a∩e).card < 2 := by
    by_contra! h
    have heq: a∩e = e :=
      eq_of_subset_of_card_le Finset.inter_subset_right (he.le.trans h)
    have heq': a∩e = a :=
      eq_of_subset_of_card_le Finset.inter_subset_left (ha.le.trans h)
    exact hne (heq.symm.trans heq')
  rw [hfilter, L77_m29 _ _ _ (Finset.subset_univ _) (by omega),card_univ,
    Fintype.card_fin]
  split
  · rename_i h
    obtain ⟨i,hi,hj⟩:= not_disjoint_iff.mp h
    have hpos: 0 < (a∩e).card:= card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩
    rw [show (a∪e).card = 3 by omega]
  · rename_i h
    have hd:= Finset.disjoint_iff_inter_eq_empty.mp (not_not.mp h)
    have hzero: (a∩e).card = 0:= by simp [hd]
    rw [show (a∪e).card = 4 by omega]
lemma L77_m37 (D:ℝ) (F:Fam n)
    (hd: ∀ x:Fin n, num F (fun a => x∈a)≤D) (V:Block n) :
    (((F.filter fun a => ¬ Disjoint a V).card):ℝ)≤V.card*D := by
  let t:= fun x => F.filter fun a => x∈a
  have hsub: (F.filter fun a => ¬ Disjoint a V)⊆V.biUnion t := by
    intro a ha
    obtain ⟨ha,h⟩:= mem_filter.mp ha
    obtain ⟨x,hx,hv⟩:= not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨x,hv,mem_filter.mpr ⟨ha,hx⟩⟩
  have hle:= (card_le_card hsub).trans (card_biUnion_le (t:= t))
  have hle': (((F.filter fun a => ¬ Disjoint a V).card):ℝ) ≤
      ∑ x∈V, ((t x).card:ℝ):= by exact_mod_cast hle
  refine hle'.trans ?_
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  have h:= hd x
  unfold num at h
  convert h using 1 <;> congr!
lemma L77_m38 (U:Block n) (x:Fin n) (hx: x∉U) :
    (star U x).card = U.card ∧
      ∀ e∈star U x, x∈e ∧ e⊆insert x U ∧ e.card = 2 := by
  have hsub: pairs U⊆pairs (insert x U) := by
    intro e he
    obtain ⟨hs,hc⟩:= mem_powersetCard.mp he
    exact mem_powersetCard.mpr
      ⟨fun _ hi => mem_insert_of_mem (hs hi),hc⟩
  constructor
  · rw [star, card_sdiff_of_subset hsub, pairs, pairs, card_powersetCard,
      card_powersetCard, card_insert_of_notMem hx]
    have hc: (U.card+1).choose 2 = U.card+U.card.choose 2 := by
      simpa using Nat.choose_succ_succ U.card 1
    omega
  · intro e he
    obtain ⟨hp,hn⟩:= Finset.mem_sdiff.mp he
    obtain ⟨hs,hc⟩:= mem_powersetCard.mp hp
    refine ⟨?_,hs,hc⟩
    by_contra hnot
    apply hn
    refine mem_powersetCard.mpr ⟨?_,hc⟩
    intro v hv
    rcases mem_insert.mp (hs hv) with rfl | hv'
    · exact (hnot hv).elim
    · exact hv'
lemma L77_m39 (hb: 3 ≤ b) (P W:Fam n) (hw: inside P \ inside H⊆W)
    {uv:Block n × Fin n} (hu: uv∈stars (b-1) H P)
    (hd:Disjoint (star uv.1 uv.2) W) :
    let U:= insert uv.2 uv.1
    U∈ordinary b H ∧ free H U \ W = star uv.1 uv.2 ∧
      (free H U \ W).card = b-1 := by
  intro U
  obtain ⟨hp,hc,hx,hf⟩:= mem_filter.mp hu
  have hmem:= (mem_product.mp hp).1
  have hcard:U.card = b := by
    unfold U
    rw [card_insert_of_notMem hx,hc]
    omega
  have hstar:= (L77_m38 uv.1 uv.2 hx).1
  have hfree: free H U = pairs U:= sdiff_eq_self_of_disjoint hf
  have heq: free H U \ W = star uv.1 uv.2 := by
    rw [hfree]
    ext e
    constructor
    · intro he
      obtain ⟨he,hn⟩:= Finset.mem_sdiff.mp he
      apply Finset.mem_sdiff.mpr
      refine ⟨he,?_⟩
      intro hi
      exact hn (hw (Finset.mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨uv.1,hmem,hi⟩,Finset.disjoint_left.mp hf he⟩))
    · intro he
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1,Finset.disjoint_left.mp hd he⟩
  refine ⟨?_,heq,by rw [heq,hstar,hc]⟩
  have hnot:U∉H := by
    intro ht
    obtain ⟨e,he⟩:= card_pos.mp (show 0 < (star uv.1 uv.2).card by omega)
    have he': e∈pairs U:= (Finset.mem_sdiff.mp he).1
    exact Finset.disjoint_left.mp hf he' (mem_biUnion.mpr ⟨U,ht,he'⟩)
  have ht:U∈tests b H:= Finset.mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,hnot⟩
  refine Finset.mem_sdiff.mpr ⟨ht,?_⟩
  intro hx'
  have h2: 2≤(pairs U∩inside H).card:= (mem_filter.mp hx').2
  have hem: pairs U∩inside H = ∅:= Finset.disjoint_iff_inter_eq_empty.mp hf
  simp [hem] at h2
lemma L77_m40 (H P:Fam n) (hd: disj P) :
    (((P.filter fun U => ¬ Disjoint (pairs U) (inside H)).card) : ℝ)≤Ipair H P := by
  let T:= P.filter fun U => ¬ Disjoint (pairs U) (inside H)
  let t:= fun U => pairs U∩inside H
  have hp:Set.PairwiseDisjoint (T:Set (Block n)) t := by
    intro U hu V hv hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hs,h2⟩:= mem_powersetCard.mp (mem_inter.mp ha).1
    have hs': a⊆V:= (mem_powersetCard.mp (mem_inter.mp hb).1).1
    obtain ⟨x,hx⟩:= card_pos.mp (by omega: 0 < a.card)
    have hu':U∈P:= (mem_filter.mp (show U∈T from hu)).1
    have hv':V∈P:= (mem_filter.mp (show V∈T from hv)).1
    exact Finset.disjoint_left.mp (hd hu' hv' hne) (hs hx) (hs' hx)
  have hsub:T.biUnion t⊆inside H∩inside P := by
    intro e he
    obtain ⟨U,hU,he⟩:= mem_biUnion.mp he
    obtain ⟨hp',hf⟩:= mem_inter.mp he
    exact mem_inter.mpr ⟨hf,mem_biUnion.mpr
      ⟨U,(mem_filter.mp hU).1,hp'⟩⟩
  have hle:T.card≤(inside H∩inside P).card := by
    calc
      T.card = ∑ _U∈T, 1:= by simp
      _≤∑ U∈T, (t U).card := by
        apply sum_le_sum
        intro U hU
        obtain ⟨e,he,hf⟩:= not_disjoint_iff.mp (mem_filter.mp hU).2
        exact card_pos.mpr ⟨e,mem_inter.mpr ⟨he,hf⟩⟩
      _ = (T.biUnion t).card:= (card_biUnion hp).symm
      _≤_:= card_le_card hsub
  exact (Nat.cast_le (α:= ℝ)).mpr hle
lemma L77_m41 (c:ℕ) (P Q:Fam n) :
    (((P.filter fun U => ∃ V∈Q, 3*c < 4*(U∩V).card).card) : ℝ) ≤ bigJ c P Q := by
  let S:= (P ×ˢ Q).filter fun uv => 3*c < 4*(uv.1∩uv.2).card
  have hsub: (P.filter fun U => ∃ V∈Q, 3*c < 4*(U∩V).card) ⊆
      S.image Prod.fst := by
    intro U hu
    obtain ⟨hu,V,hv,hc⟩:= mem_filter.mp hu
    exact mem_image.mpr ⟨(U,V), mem_filter.mpr
      ⟨mem_product.mpr ⟨hu,hv⟩,hc⟩,rfl⟩
  have hle:= (card_le_card hsub).trans card_image_le
  unfold bigJ num
  convert (Nat.cast_le (α:= ℝ)).mpr hle using 1 <;> congr!
lemma L77_m42 (T:Fam n) (ht: ∀ e∈T, e.card = 2)
    (D:ℝ) (hd: ∀ x:Fin n, num T (fun e => x∈e)≤D)
    (U:Block n) :
    let J:= (univ:Block n).filter fun x => x∉U ∧ ¬ Disjoint (star U x) T
    (J.card:ℝ)≤2*U.card*D := by
  intro J
  let E:= T.filter fun a => ¬ Disjoint a U
  have hsub:J⊆unionV E := by
    intro x hx
    obtain ⟨_,hx,hn⟩:= mem_filter.mp hx
    obtain ⟨e,he,het⟩:= not_disjoint_iff.mp hn
    obtain ⟨hxe,hs,hc⟩:= (L77_m38 U x hx).2 e he
    obtain ⟨z,hz,hne⟩:= exists_mem_ne (by omega: 1 < e.card) x
    have hz': z∈U:= (mem_insert.mp (hs hz)).resolve_left hne
    have he': e∈E:= mem_filter.mpr
      ⟨het,not_disjoint_iff.mpr ⟨z,hz,hz'⟩⟩
    exact mem_biUnion.mpr ⟨e,he',hxe⟩
  have hle:J.card≤2*E.card := by
    calc
      J.card≤(unionV E).card:= card_le_card hsub
      _≤∑ e∈E, e.card:= card_biUnion_le (t:= id)
      _ = ∑ _e∈E, 2:= sum_congr rfl fun e he => ht e (mem_filter.mp he).1
      _ = 2*E.card:= by simp [mul_comm]
  have h: (J.card:ℝ)≤2*(E.card:ℝ):= by exact_mod_cast hle
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (L77_m37 D T hd U) (by norm_num))
lemma L77_m43 (F W:Fam n) (D B:ℝ)
    (hF: ∀ e∈F, e.card = 2) (hW: ∀ e∈W, e.card = 2)
    (hd: ∀ x:Fin n, num F (fun e => x∈e)≤D)
    (hb: ∀ x:Fin n, num W (fun e => x∈e)≤B) (U:Block n) :
    let A:= (univ:Block n).filter fun x =>
      x∉U ∧ Disjoint (star U x) F ∧ Disjoint (star U x) W
    (n:ℝ)≤A.card+U.card*(1+2*(D+B)) := by
  intro A
  let J:= fun T:Fam n => (univ:Block n).filter fun x => x∉U ∧ ¬ Disjoint (star U x) T
  have hsub: (univ:Block n)⊆A∪U∪J F∪J W := by
    intro x hx
    by_cases h: x∈U
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inr h)))))
    by_cases hf:Disjoint (star U x) F
    · by_cases hw:Disjoint (star U x) W
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h,hf,hw⟩))))))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,h,hw⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (mem_filter.mpr ⟨hx,h,hf⟩))))
  have hle: n≤A.card+U.card+(J F).card+(J W).card := by
    have h₀:= card_le_card hsub
    rw [card_univ,Fintype.card_fin] at h₀
    have h₁:= card_union_le A U
    have h₂:= card_union_le (A∪U) (J F)
    have h₃:= card_union_le (A∪U∪J F) (J W)
    omega
  have hle': (n:ℝ)≤(A.card:ℝ)+U.card+(J F).card+(J W).card := by
    exact_mod_cast hle
  have hj: ((J F).card:ℝ)≤2*U.card*D:= L77_m42 F hF D hd U
  have hj': ((J W).card:ℝ)≤2*U.card*B:= L77_m42 W hW B hb U
  linarith only [hle',hj,hj']
lemma L77_m44 (A:Fam n) (R:Block n → Fin n → Prop) :
    (((A ×ˢ (univ:Block n)).filter (fun uv => R uv.1 uv.2)).card:ℝ) =
      ∑ U∈A, (((univ:Block n).filter (R U)).card:ℝ) := by
  let f:= fun (uv:Block n × Fin n) => if R uv.1 uv.2 then (1:ℝ) else 0
  calc
    _ = ∑ uv∈A ×ˢ (univ:Block n), f uv := by
      unfold f
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro U _
      unfold f
      change (∑ x:Fin n, if R U x then (1:ℝ) else 0) = _
      rw [← sum_filter]
      simp
lemma L77_m45 {c:ℕ} (hc: 5 ≤ c) (D:Finset (Block n × Fin n))
    (hd: ∀ uv∈D, uv.1.card = c ∧ uv.2∉uv.1)
    (hsep: ∀ uv∈D, ∀ wz∈D, uv.1≠wz.1 → 4*(uv.1∩wz.1).card≤3*c) :
    Set.InjOn (fun uv:Block n × Fin n => insert uv.2 uv.1) (D:Set (Block n × Fin n)) := by
  rintro ⟨U,x⟩ hu ⟨V,z⟩ hv heq
  change insert x U = insert z V at heq
  obtain ⟨hu',hx⟩:= hd (U,x) hu
  obtain ⟨hv',hz⟩:= hd (V,z) hv
  change U.card = c at hu'
  change V.card = c at hv'
  change x∉U at hx
  change z∉V at hz
  have hsub:U∪V⊆insert x U := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact mem_insert_of_mem ha
    · rw [heq]
      exact mem_insert_of_mem ha
  have hle:= card_le_card hsub
  rw [card_insert_of_notMem hx] at hle
  have hadd:= card_union_add_card_inter U V
  have huv:U = V := by
    by_contra hne
    have hsmall: 4*(U∩V).card≤3*c:= hsep (U,x) hu (V,z) hv hne
    omega
  subst V
  have hmem: x∈insert z U:= by rw [← heq]; simp
  have hxz:= (mem_insert.mp hmem).resolve_right hx
  subst z
  rfl
lemma L77_m46 {c:ℕ} (hc: 0 < c) (P Q:Fam n)
    (hp: disj P) (hq: disj Q) (T V:Finset (Block n × Fin n))
    (ht: ∀ uv∈T, uv.1∈P ∧ uv.1.card = c ∧
      ∀ A∈Q, 4*(uv.1∩A).card≤3*c)
    (hv: ∀ uv∈V, uv.1∈Q) :
    Disjoint T V ∧
      ∀ uv∈T∪V, ∀ wz∈T∪V, uv.1≠wz.1 → 4*(uv.1∩wz.1).card≤3*c := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro uv hu hu'
    have h:= (ht uv hu).2.2 uv.1 (hv uv hu')
    have heq: uv.1∩uv.1 = uv.1:= by simp
    rw [heq,(ht uv hu).2.1] at h
    omega
  · intro uv hu wz hw hne
    rcases mem_union.mp hu with hu | hu <;>
      rcases mem_union.mp hw with hw | hw
    · have hd:Disjoint uv.1 wz.1:= hp (ht uv hu).1 (ht wz hw).1 hne
      simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
    · exact (ht uv hu).2.2 _ (hv wz hw)
    · rw [Finset.inter_comm]
      exact (ht wz hw).2.2 _ (hv uv hu)
    · have hd:Disjoint uv.1 wz.1:= hq (hv uv hu) (hv wz hw) hne
      simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
lemma L77_m47 (S:Fam n) (V:Block n) (b t:ℕ)
    (hs: ∀ U∈S, U.card = b ∧ (U∩V).card = t) :
    S.card≤V.card.choose t*(n-V.card).choose (b-t) := by
  let I:= V.powersetCard t
  let J:= ((univ:Block n) \ V).powersetCard (b-t)
  have hle:S.card≤(I ×ˢ J).card := by
    apply card_le_card_of_injOn (fun U => (U∩V, U \ V))
    · intro U hu
      obtain ⟨hc,ht⟩:= hs U hu
      have hd:= card_sdiff_add_card_inter U V
      exact mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨Finset.inter_subset_right,ht⟩,
         mem_powersetCard.mpr ⟨sdiff_subset_sdiff (Finset.subset_univ _)
           (fun _ h => h),show (U \ V).card = b-t by omega⟩⟩
    · intro U _ T _ heq
      have h₁:U∩V = T∩V:= congrArg Prod.fst heq
      have h₂:U \ V = T \ V:= congrArg Prod.snd heq
      calc
        U = U \ V∪U∩V:= (sdiff_union_inter U V).symm
        _ = T \ V∪T∩V:= by rw [h₁,h₂]
        _ = T:= sdiff_union_inter T V
  unfold I J at hle
  rw [card_product,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (Finset.subset_univ _),card_univ,Fintype.card_fin] at hle
  exact hle
lemma L77_m48 {α:Type} (I:Finset α) (g:α → ℕ) (J:Finset ℕ)
    (hJ: ∀ i∈I, g i∈J) (v:α → ℝ) (f:ℕ → ℝ)
    (h: ∀ j∈J, (∑ i∈I with g i = j, v i) ≤ f j) :
    (∑ i∈I, v i)≤∑ j∈J, f j := by
  refine le_trans (le_of_eq ?_) (sum_le_sum h)
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact (sum_ite_eq_of_mem J (g i) (fun _ => v i) (hJ i hi)).symm
lemma L77_m49 (U V W:Block n) :
    U∩(V∪W) = (U∩(V \ W))∪(U∩W) ∧
    (U∩(V∪W)).card = (U∩(V \ W)).card+(U∩W).card := by
  have heq:U∩(V∪W) = (U∩(V \ W))∪(U∩W) := by
    ext i
    simp only [mem_inter,mem_union,Finset.mem_sdiff]
    tauto
  have hd:Disjoint (U∩(V \ W)) (U∩W) := by
    apply Finset.disjoint_left.mpr
    exact fun _ hi hj => (Finset.mem_sdiff.mp (mem_inter.mp hi).2).2
      (mem_inter.mp hj).2
  exact ⟨heq, by rw [heq, card_union_of_disjoint hd]⟩
lemma L77_m50 (U V W:Block n) (hw:W.card = b)
    (hvw: (V∩W).card = 2) (hu:U.card = b) (hne:U≠W)
    (ho: (U∩(V \ W)).card≤(U∩(W \ V)).card) :
    let t:= (U∩(V∪W)).card
    let a:= (U∩(V \ W)).card
    let d:= (U∩(W \ V)).card
    t ≤ b ∧ t-2-a ≤ d ∧ a∈Finset.Icc (if t = b then 1 else 0) (t/2) := by
  intro t a d
  have heq: t = a+(U∩W).card:= (L77_m49 U V W).2
  have h₁: d≤(U∩W).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hj⟩:= mem_inter.mp hi
    exact mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp hj).1⟩
  have h₂: (U∩W).card ≤ d+2 := by
    have hh:U∩W⊆U∩(W \ V)∪(V∩W) := by
      intro i hi
      obtain ⟨hi,hj⟩:= mem_inter.mp hi
      by_cases hk: i∈V
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hk,hj⟩))
      · exact mem_union.mpr (Or.inl
          (mem_inter.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨hj,hk⟩⟩))
    rw [← hvw]
    exact (card_le_card hh).trans (card_union_le _ _)
  have h₃: (U∩W).card < b := by
    by_contra! h
    have h₁':U∩W = U:= eq_of_subset_of_card_le Finset.inter_subset_left
      (hu.le.trans h)
    have h₂':U∩W = W:= eq_of_subset_of_card_le Finset.inter_subset_right
      (hw.le.trans h)
    exact hne (h₁'.symm.trans h₂')
  change a ≤ d at ho
  refine ⟨(card_le_card Finset.inter_subset_left).trans hu.le,by omega,
    mem_Icc.mpr ⟨?_,by omega⟩⟩
  split <;> omega
lemma L77_m51 (S:Fam n) (V W:Block n) (hv:V.card = b) (hw:W.card = b)
    (t a:ℕ) (hs: ∀ U∈S, U.card = b ∧ (U∩(V∪W)).card = t ∧
      (U∩(V \ W)).card = a) :
    S.card≤(b.choose a)*(b.choose (t-a)*(n-(V∪W).card).choose (b-t)) := by
  let I:= V.powersetCard a
  let J:= W.powersetCard (t-a)
  let K:= ((univ:Block n) \ (V∪W)).powersetCard (b-t)
  have hcard:S.card≤(I ×ˢ (J ×ˢ K)).card := by
    apply card_le_card_of_injOn
      (fun U => (U∩(V \ W), U∩W, U \ (V∪W)))
    · intro U hu
      obtain ⟨hc,ht,ha⟩:= hs U hu
      have heq:= (L77_m49 U V W).2
      have hd:= card_sdiff_add_card_inter U (V∪W)
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,ha⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr
          ⟨Finset.inter_subset_right,show (U∩W).card = t-a by omega⟩,mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff (Finset.subset_univ _) (fun _ h => h),show (U \ (V∪W)).card = b-t by omega⟩⟩⟩
      intro i hi
      exact (Finset.mem_sdiff.mp (mem_inter.mp hi).2).1
    · intro U _ R _ heq
      have h₁:U∩(V \ W) = R∩(V \ W):= congrArg Prod.fst heq
      have h₂:U∩W = R∩W:= congrArg Prod.fst (congrArg Prod.snd heq)
      have h₃:U \ (V∪W) = R \ (V∪W):= congrArg Prod.snd (congrArg Prod.snd heq)
      have h₄:U∩(V∪W) = R∩(V∪W) := by
        rw [(L77_m49 U V W).1,(L77_m49 R V W).1,h₁,h₂]
      calc
        U = U \ (V∪W)∪U∩(V∪W):= (sdiff_union_inter _ _).symm
        _ = R \ (V∪W)∪R∩(V∪W):= by rw [h₃,h₄]
        _ = R:= sdiff_union_inter _ _
  unfold I J K at hcard
  rw [card_product,card_product,card_powersetCard,
    card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (Finset.subset_univ _), card_univ,Fintype.card_fin,
    hv,hw] at hcard
  exact hcard
lemma L77_m52 (U V W:Block n) (T:Fam n) (ht:T⊆pairs V∪pairs W) :
    let Z:= U∩(V∪W)
    let A:= U∩(V \ W)
    let B:= U∩(W \ V)
    (pairs U∩T).card+A.card*B.card≤Z.card.choose 2 := by
  intro Z A B
  have hsub: pairs U∩T⊆pairs Z := by
    intro e he
    obtain ⟨hu,hmem⟩:= mem_inter.mp he
    obtain ⟨hs,hc⟩:= mem_powersetCard.mp hu
    refine mem_powersetCard.mpr ⟨?_,hc⟩
    intro i hi
    apply mem_inter.mpr
    refine ⟨hs hi,mem_union.mpr ?_⟩
    rcases mem_union.mp (ht hmem) with hv | hw
    · exact Or.inl ((mem_powersetCard.mp hv).1 hi)
    · exact Or.inr ((mem_powersetCard.mp hw).1 hi)
  have ha (v) (hv: v∈A) : v∈Z ∧ v∈V ∧ v∉W := by
    obtain ⟨hu,hv⟩:= mem_inter.mp hv
    obtain ⟨hv,hn⟩:= Finset.mem_sdiff.mp hv
    exact ⟨mem_inter.mpr ⟨hu,mem_union.mpr (Or.inl hv)⟩,hv,hn⟩
  have hb (v) (hv: v∈B) : v∈Z ∧ v∈W ∧ v∉V := by
    obtain ⟨hu,hv⟩:= mem_inter.mp hv
    obtain ⟨hv,hn⟩:= Finset.mem_sdiff.mp hv
    exact ⟨mem_inter.mpr ⟨hu,mem_union.mpr (Or.inr hv)⟩,hv,hn⟩
  have hneq (v w) (hv: v∈A) (hw: w∈B) : v≠w :=
    fun h => (ha v hv).2.2 (h.symm ▸ (hb w hw).2.1)
  have hle: (A ×ˢ B).card≤(pairs Z \ (pairs U∩T)).card := by
    apply card_le_card_of_injOn (fun vw => ({vw.1,vw.2} : Block n))
    · intro vw h
      obtain ⟨hv,hw⟩:= mem_product.mp h
      refine Finset.mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨?_,card_pair (hneq _ _ hv hw)⟩,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with hi | hi
        · rw [hi]
          exact (ha _ hv).1
        · rw [mem_singleton.mp hi]
          exact (hb _ hw).1
      · intro hm
        rcases mem_union.mp (ht (mem_inter.mp hm).2) with he | he
        · exact (hb _ hw).2.2 ((mem_powersetCard.mp he).1 (by simp))
        · exact (ha _ hv).2.2 ((mem_powersetCard.mp he).1 (by simp))
    · rintro ⟨v,w⟩ h ⟨v',w'⟩ h' heq
      obtain ⟨hv,hw⟩:= mem_product.mp h
      obtain ⟨hv',hw'⟩:= mem_product.mp h'
      change ({v,w} : Block n) = {v',w'} at heq
      have hvv: v∈({v',w'} : Block n):= by rw [← heq]; simp
      have hww: w∈({v',w'} : Block n):= by rw [← heq]; simp
      have heq₁: v = v':= (mem_insert.mp hvv).resolve_right
        (fun h => hneq v w' hv hw' (mem_singleton.mp h))
      have heq₂: w = w':= mem_singleton.mp ((mem_insert.mp hww).resolve_left
        (Ne.symm (hneq v' w hv' hw)))
      subst v'
      subst w'
      rfl
  have hu:= card_le_card hsub
  rw [card_product, card_sdiff_of_subset hsub] at hle
  have hz: (pairs Z).card = Z.card.choose 2:= card_powersetCard _ _
  omega
lemma L77_m53 (c:ℕ) (P Q:Fam n) : bigJ c P Q = bigJ c Q P := by
  have hcast (A B:Fam n) : bigJ c A B =
      (((A ×ˢ B).filter fun uv => 3*c < 4*(uv.1∩uv.2).card).card:ℝ) := by
    unfold bigJ num
    congr!
  rw [hcast P Q,hcast Q P]
  congr 1
  refine card_bij (fun uv _ => (uv.2,uv.1)) ?_ ?_ ?_
  · intro uv h
    obtain ⟨hm,hc⟩:= mem_filter.mp h
    obtain ⟨hu,hv⟩:= mem_product.mp hm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,?_⟩
    change 3*c < 4*(uv.2∩uv.1).card
    rw [Finset.inter_comm]
    exact hc
  · rintro ⟨u,v⟩ _ ⟨x,z⟩ _ heq
    have h₁: v = z:= congrArg Prod.fst heq
    have h₂: u = x:= congrArg Prod.snd heq
    subst x
    subst z
    rfl
  · intro uv h
    obtain ⟨hm,hc⟩:= mem_filter.mp h
    obtain ⟨hu,hv⟩:= mem_product.mp hm
    refine ⟨(uv.2,uv.1), mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,?_⟩,rfl⟩
    change 3*c < 4*(uv.2∩uv.1).card
    rw [Finset.inter_comm]
    exact hc
lemma L77_m54 (hb: 2 ≤ b) (P:Fam n)
    (U:Block n) (hu:U∈ordinary b H) :
    let c:= b-1
    let R:= ((P.filter fun V => V.card = c) ×ˢ (univ:Block n)).image
      fun uv => insert uv.2 uv.1
    (∃ V∈P, V.card = c ∧ V⊆U) ↔ U∈R := by
  intro c R
  have ht:= (Finset.mem_sdiff.mp hu).1
  have hc:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
  constructor
  · rintro ⟨V,hv,hc',hs⟩
    obtain ⟨x,hx,hx'⟩:= exists_mem_notMem_of_card_lt_card (by
      unfold c at hc'
      omega:V.card < U.card)
    refine mem_image.mpr ⟨(V,x),mem_product.mpr
      ⟨mem_filter.mpr ⟨hv,hc'⟩,mem_univ _⟩,?_⟩
    change insert x V = U
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hx
      · exact hs ha
    · rw [card_insert_of_notMem hx']
      unfold c at hc'
      omega
  · intro hR
    obtain ⟨uv,hv,rfl⟩:= mem_image.mp hR
    obtain ⟨hp',hc'⟩:= mem_filter.mp (mem_product.mp hv).1
    exact ⟨uv.1,hp',hc',fun _ h' => mem_insert_of_mem h'⟩
lemma L77_m55 {α β:Type} [DecidableEq β] (S:Finset α) (T:Finset β)
    (f:α → β) (w:α → ℝ) (a:ℝ)
    (h: ∀ x∈S, f x∈T) (hc: ∀ y∈T, (∑ x∈S with f x = y, w x) ≤ a) :
    (∑ x∈S, w x)≤(T.card:ℝ)*a := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (le_of_eq ?_) (sum_le_sum hc)
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  exact (sum_ite_eq_of_mem T (f x) (fun _ => w x) (h x hx)).symm
lemma L77_m56 (n k:ℕ) (hn: 0 < (n:ℝ)) (hk: k ≤ n) (a:ℝ) (ha: 0 ≤ a) :
    let C:= a*(1+(k:ℝ)/n)
    C+C*(1/(2*(n:ℝ))) ≤ a*(1+((k:ℝ)+1)/n) := by
  intro C
  have hle:C≤2*a := by
    have hk': (k:ℝ)/n≤1:= (div_le_iff₀ hn).mpr (by
      rw [one_mul]
      exact Nat.cast_le.mpr hk)
    unfold C
    nlinarith only [ha,hk']
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hle (show 0≤1/(2*(n:ℝ)) by positivity))) (le_of_eq ?_)
  unfold C
  field_simp
  ring
lemma L77_m57 (H P:Fam n) (U:Block n) :
    (pairs U∩(inside P \ inside H)).card≤∑ V∈P, (U∩V).card.choose 2 := by
  have hsub: pairs U∩(inside P \ inside H)⊆P.biUnion (fun V => pairs (U∩V)) := by
    intro e he
    obtain ⟨hu,hp⟩:= mem_inter.mp he
    obtain ⟨V,hv,hv'⟩:= mem_biUnion.mp (Finset.mem_sdiff.mp hp).1
    obtain ⟨hs,hc⟩:= mem_powersetCard.mp hu
    have hV:= (mem_powersetCard.mp hv').1
    exact mem_biUnion.mpr ⟨V,hv,mem_powersetCard.mpr
      ⟨fun _ h' => mem_inter.mpr ⟨hs h',hV h'⟩,hc⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  apply sum_congr rfl
  intro V _
  exact card_powersetCard _ _
lemma L77_m58 {α:Type} [DecidableEq α] (P:Finset α) (f:α → ℕ) :
    min 2 (∑ V∈P, f V)≤∑ V∈P, min 2 (f V) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert V P hv ih =>
    rw [sum_insert hv,sum_insert hv]
    omega
lemma L77_m59 (b t a:ℕ) (ht: t ≤ b) (ht': 2 ≤ t) (ha: a ≤ t/2) :
    t.choose 2-a*(t-2-a)+(t*(b-t)+a*(t-2-a)) ≤ b.choose 2 := by
  have hlt: a*(t-2-a) ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    have h₁:= Nat.mul_le_mul (by omega: 2*a ≤ t) (by omega: t-2-a ≤ t-1)
    rw [mul_assoc] at h₁
    omega
  have hle: t.choose 2+t*(b-t) ≤ b.choose 2 := by
    rw [Nat.choose_two_right,Nat.choose_two_right]
    have he: t*(t-1)+2*(t*(b-t))+(b-t)*(b-t-1) = b*(b-1) := by
      by_cases ht0: t = b
      · subst b
        simp
      · have h₁: b = t+(b-t):= by omega
        have h₂: b-1 = (t-1)+(b-t):= by omega
        have h₃: b-t = (b-t-1)+1:= by omega
        have h₄: t = t-1+1:= by omega
        nlinarith only [congrArg (fun x:ℕ => x*(b-1)) h₁,
          congrArg (fun x:ℕ => (t+(b-t))*x) h₂,
          congrArg (fun x:ℕ => (b-t)*x) h₃,
          congrArg (fun x:ℕ => (b-t)*x) h₄]
    omega
  omega
lemma L77_m60 (b t a:ℕ) (ht: t ≤ b) (ht': 2 ≤ t) (ha: a ≤ t/2) :
    8*pwr (t.choose 2-a*(t-2-a))*(2:ℝ)^(-d b) ≤
      8/pwr (t*(b-t)+a*(t-2-a)) := by
  have hle:= pow_le_pow_right₀ (one_le_two: (1:ℝ)≤2) (L77_m59 b t a ht ht' ha)
  rw [pow_add] at hle
  unfold pwr d
  rw [rpow_neg zero_le_two,rpow_natCast]
  field_simp
  linarith only [hle]
lemma L77_m61 (n:ℕ) (a:ℝ) : 0 ≤ powN n a :=
  rpow_nonneg (Nat.cast_nonneg _) _
lemma L77_m62 {U:Block n} (hu:U∈tests b H) : U.card = b :=
  (mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2
lemma L77_m63 {U:Block n} (hu:U∈ordinary b H) :
    U.card = b ∧ (pairs U∩inside H).card≤1 ∧
    fair (free H U)≤2*(2:ℝ)^(-d b) := by
  obtain ⟨ht,he⟩:= Finset.mem_sdiff.mp hu
  have hc:= L77_m62 ht
  have h': ¬ 2≤(pairs U∩inside H).card :=
    fun h => he (mem_filter.mpr ⟨ht,h⟩)
  have hw:= (L77_m33 H b hc ht).2.1
  rw [if_pos hu] at hw
  exact ⟨hc,by omega,hw⟩
lemma L77_m64 {U:Block n} (hu:U∈tests b H)
    {S:Fam n} (hs:S⊆pairs U) :
    (S.card:ℝ) ≤ d b := by
  have hc:= card_le_card hs
  rw [pairs,card_powersetCard,L77_m62 hu] at hc
  exact Nat.cast_le.mpr hc
lemma L77_m65 {α:Type} (p:α → ℝ)
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (S:Finset α) : 0 ≤ allOn p S :=
  prod_nonneg fun e _ => (hp e).1
lemma L77_m66 {α:Type} [DecidableEq α] (p:α → ℝ)
    (A B:Finset α) : allOn p A*allOn p (B \ A) = allOn p (A∪B) := by
  unfold allOn
  rw [← prod_union (by exact Finset.disjoint_sdiff)]
  congr 1
  ext x
  simp only [mem_union,Finset.mem_sdiff]
  tauto
lemma L77_m67 {α:Type} [DecidableEq α] (p:α → ℝ)
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) {A B:Finset α} (hab:A⊆B) :
    allOn p B ≤ allOn p A := by
  have hle: allOn p (B \ A)≤1:= prod_le_one
    (fun i _ => (hp i).1) (fun i _ => (hp i).2.le)
  have he:= L77_m66 p A B
  rw [Finset.union_eq_right.mpr hab] at he
  rw [← he]
  exact mul_le_of_le_one_right (L77_m65 p hp _) hle
lemma L77_m68 {U V e:Block n} (he: e∈pairs U) (hf: e∈pairs V)
    (hc: (U∩V).card = 2) : ∀ a∈pairs U, a∈pairs V → a = e := by
  have h' (a:Block n) (ha: a∈pairs U) (hb: a∈pairs V) : a = U∩V := by
    obtain ⟨hs,ht⟩:= mem_powersetCard.mp ha
    exact eq_of_subset_of_card_le (Finset.subset_inter hs (mem_powersetCard.mp hb).1)
      (by rw [ht,hc])
  exact fun a ha hb => (h' a ha hb).trans (h' e he hf).symm
lemma L77_m69 {U V e:Block n} (he: e∈pairs U) (hf: e∈pairs V)
    (hs: ∀ a∈pairs U, a∈pairs V → a = e) : (U∩V).card = 2 := by
  have hq: pairs (U∩V) = {e} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro ha
      obtain ⟨hs',hc⟩:= mem_powersetCard.mp ha
      exact hs a (mem_powersetCard.mpr ⟨hs'.trans Finset.inter_subset_left,hc⟩)
        (mem_powersetCard.mpr ⟨hs'.trans Finset.inter_subset_right,hc⟩)
    · rintro rfl
      exact mem_powersetCard.mpr ⟨Finset.subset_inter (mem_powersetCard.mp he).1
        (mem_powersetCard.mp hf).1,(mem_powersetCard.mp he).2⟩
  have hc:= congrArg card hq
  rw [pairs,card_powersetCard,card_singleton,Nat.choose_two_right] at hc
  have hu: 2≤(U∩V).card := by
    rw [← (mem_powersetCard.mp he).2]
    exact card_le_card (Finset.subset_inter (mem_powersetCard.mp he).1
      (mem_powersetCard.mp hf).1)
  by_contra hne
  have hm:= Nat.mul_le_mul (show 3≤(U∩V).card by omega)
    (show 2≤(U∩V).card-1 by omega)
  omega
lemma L77_m70 {U V:Fam n} (h:V⊆U) :
    fair V = pwr (U \ V).card*fair U := by
  have hc:= card_sdiff_of_subset h
  have hl:= card_le_card h
  unfold fair pwr
  conv_rhs => rhs; rw [show U.card = (U \ V).card+V.card by omega, pow_add]
  field_simp
lemma L77_m71 {U V:Fam n} (h:V⊆U) (hc: (U \ V).card≤1) :
    fair V≤2*fair U := by
  rw [L77_m70 h]
  apply mul_le_mul_of_nonneg_right _ (by unfold fair pwr; positivity)
  simpa only [pwr,pow_one] using pow_le_pow_right₀ (by norm_num: 1≤(2:ℝ)) hc
lemma L77_m72 {α:Type} [DecidableEq α] (A S:Finset α) (ha:A⊆S)
    (p:Block n → ℝ) (E:α → Fam n) (sel:α → α → Prop) :
    let u:= fun i => allOn p (E i)
    let c:= fun i j => if sel i j then allOn p (E i∪E j)-u i*u j else 0
    let g:= fun i j => if sel i j then (if j∈A then (1:ℝ)/2 else 1)*
      (allOn p (E j \ E i)-allOn p (E j)) else 0
    (∑ i∈A, (-u i + ∑ j∈S \ A, c i j))+(∑ i∈A, ∑ j∈A, c i j)/2 =
      ∑ i∈A, u i*(-1 + ∑ j∈S, g i j) := by
  intro u c g
  rw [sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_add, mul_neg_one, mul_sum,← sum_sdiff ha (f:= fun j => u i*g i j),
    add_assoc,sum_div]
  congr 1
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j hj
    simp only [g,c,if_neg (Finset.mem_sdiff.mp hj).2,u,← L77_m66 p]
    split <;> ring
  · apply sum_congr rfl
    intro j hj
    simp only [g,c,if_pos hj,u,← L77_m66 p]
    split <;> ring
lemma L77_m73 (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (i:Block n) (g:Block n → ℝ)
    (hg: ∀ j, g j≠0 → j∈ordinary b H ∧ (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)) :
    (∑ j∈tests b H, g j) =
      ∑ e∈E i, ∑ j∈ordinary b H with e∈free H j, if e∈E j then g j else 0 := by
  rw [← sum_subset (show ordinary b H⊆tests b H from sdiff_subset)
    (fun j _ hj => Classical.byContradiction fun h => hj (hg j h).1)]
  simp only [sum_filter]
  rw [sum_comm (s:= E i)]
  apply sum_congr rfl
  intro j hj
  by_cases h0: g j = 0
  · simp [h0]
  obtain ⟨_,hc,hh⟩:= hg j h0
  obtain ⟨e,hj',hi'⟩:= not_disjoint_iff.mp hh
  rw [sum_eq_single_of_mem e hi']
  · rw [if_pos (hs j hj'),if_pos hj']
  · intro a ha hne
    have hnot: a∉E j:= fun hm => hne (L77_m68 (Finset.mem_sdiff.mp (hs i hi')).1
      (Finset.mem_sdiff.mp (hs j hj')).1 hc a (Finset.mem_sdiff.mp (hs i ha)).1
      (Finset.mem_sdiff.mp (hs j hm)).1)
    simp [hnot]
lemma L77_m74 (hb: 5 ≤ b)
    {i:Block n} (hi: i∈ordinary b H) :
    2*(b-1)≤(free H i).card := by
  obtain ⟨hc,hs,_⟩:= L77_m63 hi
  have hl:= Nat.mul_le_mul hb (le_refl (b-1))
  have ht: (free H i).card+(pairs i∩inside H).card = (pairs i).card :=
    card_sdiff_add_card_inter _ _
  rw [pairs,card_powersetCard,hc,Nat.choose_two_right] at ht
  unfold pairs at hs
  omega
lemma L77_m75 (hb: 5 ≤ b) (W:Fam n) (U:Block n)
    (ho:U∈ordinary b H) (hm: (free H U∩W).card = 1) :
    2≤(free H U \ W).card := by
  have hc:= L77_m74 hb ho
  have h₂:= card_sdiff_add_card_inter (free H U) W
  omega
lemma L77_m76 {i j:Block n} (hi: i.card = b) (hj: j.card = b)
    (hne: i≠j) {T V:Fam n} (ht:T⊆pairs i) (hv:V⊆pairs j)
    (hh: ¬ Disjoint T V) :
    2≤(i∩j).card ∧ (i∩j).card ≤ b-1 := by
  obtain ⟨a,ha,hb⟩:= not_disjoint_iff.mp hh
  obtain ⟨ha',hc⟩:= mem_powersetCard.mp (ht ha)
  have hl:= card_le_card (Finset.subset_inter ha' (mem_powersetCard.mp (hv hb)).1)
  refine ⟨hc.ge.trans hl,?_⟩
  by_contra! hbad
  have h₁: i∩j = i:= eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h₂: i∩j = j:= eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h₁.symm.trans h₂)
lemma L77_m77 {i j:Block n} (hc: (i∩j).card = 2)
    {T V:Fam n} (ht:T⊆pairs i) (hv:V⊆pairs j) :
    (T∩V).card≤1 := by
  have hsub: (T∩V)⊆pairs (i∩j) := by
    intro a ha
    obtain ⟨ha,hb⟩:= mem_inter.mp ha
    obtain ⟨ha,hc⟩:= mem_powersetCard.mp (ht ha)
    exact mem_powersetCard.mpr
      ⟨Finset.subset_inter ha (mem_powersetCard.mp (hv hb)).1,hc⟩
  have hx:= card_le_card hsub
  rw [pairs,card_powersetCard,hc,Nat.choose_self] at hx
  exact hx
lemma L77_m78 {α:Type} [DecidableEq α] (S R:Finset α)
    (P:α → Prop) [DecidablePred P] (f:α → ℝ) (hf: ∀ j, 0 ≤ f j) :
    (∑ j∈S with P j, f j) ≤
      (∑ j∈R with P j, f j)+(∑ j∈S \ R with P j, f j) := by
  rw [← sum_union (Finset.disjoint_sdiff.mono (filter_subset P R)
    (filter_subset P (S \ R)))]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hf j)
  intro j hj
  obtain ⟨hs,hp⟩:= mem_filter.mp hj
  by_cases hr: j∈R
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,hr⟩,hp⟩)
lemma L77_m79 {α:Type} [DecidableEq α] (S:Finset α) (i:α) (P:α → Prop) [DecidablePred P]
    (f:α → ℝ) :
    (∑ j∈S.erase i with P j, f j) =
      ∑ j∈S with i≠j ∧ P j, f j := by
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_filter,mem_erase,ne_comm (a:=i)]
  tauto
lemma L77_m80 {α:Type} [DecidableEq α]
    (S R:Finset α) (p:Block n → ℝ) (hp: ∀ e, 0 ≤ p e ∧ p e < 1)
    (E:α → Fam n) (sel:α → α → Prop) (i:α)
    (hr: ∀ j, sel i j → j∈R ∧ i≠j ∧ ¬ Disjoint (E j) (E i)) :
    let u:= fun i => allOn p (E i)
    let q:= fun j => allOn p (E j \ E i)
    let J:= fun k => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn p (E i∪E k) else 0
    let P:= fun j => ¬ Disjoint (E j) (E i) ∧ ¬ sel i j
    u i*(∑ j∈S.erase i with P j, q j) ≤
      u i*(∑ j∈R with i≠j ∧ P j, q j)+(∑ j∈S \ R, J j) := by
  intro u q J P
  rw [L77_m79 S i P]
  refine (mul_le_mul_of_nonneg_left (L77_m78 S R _ q (fun j => L77_m65 p hp _))
    (L77_m65 p hp _)).trans ?_
  rw [mul_add]
  apply add_le_add le_rfl
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro j hj
  have hn: ¬ sel i j:= fun h => (Finset.mem_sdiff.mp hj).2 (hr j h).1
  simp only [J,P,hn,not_false_eq_true,and_true,q,L77_m66]
  try exact le_rfl
lemma L77_m81 {α:Type} [DecidableEq α]
    (S R:Finset α) (p:Block n → ℝ) (hp: ∀ e, 0 ≤ p e ∧ p e < 1)
    (E:α → Fam n) (sel:α → α → Prop) (i:α)
    (r:ℝ) (hr: ∀ j, sel i j → j∈R ∧ i≠j)
    (h₁: (∑ j∈S.erase i with sel i j, allOn p (E j \ E i)) ≤ r)
    (h₂: ∀ j, sel i j →
      (∑ k∈R with i≠k ∧ k≠j ∧ ¬ Disjoint (E k) (E i∪E j),
        allOn p (E k \ (E i∪E j))) ≤ r) :
    let u:= fun i => allOn p (E i)
    let q:= fun j => allOn p (E j \ E i)
    let P:= fun j k => k≠j ∧ ¬ Disjoint (E k) (E i∪E j)
    let K:= fun j k => if sel i j ∧ i≠k ∧ P j k then
      allOn p (E i∪E j∪E k) else 0
    u i*(∑ j∈S.erase i with sel i j, q j *
      (∑ k∈S.erase i with P j k, allOn p (E k \ (E i∪E j)))) ≤
      u i*r^2 + ∑ k∈S \ R, ∑ j∈S, K j k := by
  intro u q P K
  let A:= (S.erase i).filter (sel i)
  have h0: 0 ≤ u i:= L77_m65 p hp _
  have hq (j) : 0 ≤ q j:= L77_m65 p hp _
  have hr0: 0 ≤ r:= (sum_nonneg fun j _ => hq j).trans h₁
  have hmul: (∑ j∈A, u i*q j*r) ≤ u i*r^2 := by
    rw [← sum_mul,← mul_sum,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ h0) hr0
  have he (k) (j) (hj: j∈S) (ha: j∉A) : K j k = 0 := by
    apply if_neg
    intro ht
    exact ha (mem_filter.mpr
      ⟨mem_erase.mpr ⟨(hr j ht.1).2.symm,hj⟩,ht.1⟩)
  have heq: (∑ k∈S \ R, ∑ j∈S, K j k) = ∑ j∈A, ∑ k∈S \ R, K j k := by
    rw [sum_comm]
    symm
    apply sum_subset ((filter_subset _ _).trans (erase_subset _ _))
    exact fun j hj ha => sum_eq_zero (fun k _ => he k j hj ha)
  rw [heq]
  refine le_trans ?_ (add_le_add hmul le_rfl)
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j hj
  have hs:= (mem_filter.mp hj).2
  rw [L77_m79 S i (P j),← mul_assoc]
  have hl:= L77_m78 S R (fun k => i≠k ∧ P j k)
    (fun k => allOn p (E k \ (E i∪E j))) (fun k => L77_m65 p hp _)
  refine (mul_le_mul_of_nonneg_left (hl.trans (add_le_add (h₂ j hs) le_rfl))
    (mul_nonneg h0 (hq j))).trans ?_
  rw [mul_add]
  apply add_le_add le_rfl
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro k _
  simp only [K,hs,true_and,u,q,L77_m66]
  try exact le_rfl
lemma L77_m82 (p:Block n → ℝ) (E:Block n → Fam n) (S:Fam n) (k:Block n) :
    let J:= fun i => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn p (E i∪E k) else 0
    (∑ i∈S, J i) = allOn p (E k) *
      ∑ i∈S with i≠k ∧ ¬ Disjoint (E k) (E i), allOn p (E i \ E k) := by
  intro J
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [J,L77_m66,Finset.union_comm (E k)]
lemma L77_m83 (P Q:Fam n) (hp: disj P) (hq: disj Q)
    (e:Block n) (he: e.card = 2) :
    ((P∪Q).filter fun A => ¬ Disjoint A e).card≤4 := by
  have hh (S:Fam n) (hs: disj S) : (S.filter fun A => ¬ Disjoint A e).card≤2 := by
    let T:= fun x => S.filter fun A => x∈A
    have hsub: (S.filter fun A => ¬ Disjoint A e)⊆e.biUnion T := by
      intro A ha
      obtain ⟨ha,hd⟩:= mem_filter.mp ha
      obtain ⟨x,hx,hxe⟩:= not_disjoint_iff.mp hd
      exact mem_biUnion.mpr ⟨x,hxe,mem_filter.mpr ⟨ha,hx⟩⟩
    have ht (x) (_: x∈e) : (T x).card≤1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,hx⟩:= mem_filter.mp ha
      obtain ⟨hb,hy⟩:= mem_filter.mp hb
      exact Classical.byContradiction fun hne => Finset.disjoint_left.mp (hs ha hb hne) hx hy
    refine (card_le_card hsub).trans (card_biUnion_le.trans
      ((sum_le_sum ht).trans ?_))
    simp [he]
  rw [filter_union]
  exact (card_union_le _ _).trans ((add_le_add (hh P hp) (hh Q hq)).trans (by norm_num))
lemma L77_m84 (P Q X:Fam n) (hp: disj P) (hq: disj Q) (hc: (P∪Q).card≤2*n)
    (F:Block n → Fam n)
    (hs: ∀ i∈X, ∃ A∈P∪Q, ∃ x, x∉A ∧ i = insert x A ∧ F i = star A x) :
    (X.card:ℝ)≤2*(n:ℝ)^2 ∧
    ∀ e:Block n, e.card = 2 → (X.filter fun i => e∈F i).card≤8 := by
  let g:= fun t:Block n × Fin n => insert t.2 t.1
  constructor
  · have hsub:X⊆((P∪Q) ×ˢ (univ:Block n)).image g := by
      intro i hi
      obtain ⟨A,ha,x,_,he,_⟩:= hs i hi
      exact mem_image.mpr ⟨(A,x),mem_product.mpr ⟨ha,mem_univ _⟩,he.symm⟩
    have hle:= (card_le_card hsub).trans card_image_le
    rw [card_product,card_univ,Fintype.card_fin] at hle
    rw [sq,← mul_assoc]
    exact_mod_cast hle.trans (Nat.mul_le_mul_right _ hc)
  · intro e he
    let T:= (P∪Q).filter fun A => ¬ Disjoint A e
    have hsub: (X.filter fun i => e∈F i)⊆(T ×ˢ e).image g := by
      intro i hi
      obtain ⟨hi,hf⟩:= mem_filter.mp hi
      obtain ⟨A,ha,x,hx,he',hu⟩:= hs i hi
      rw [hu] at hf
      obtain ⟨hx',hs',_⟩:= (L77_m38 A x hx).2 e hf
      have hne: ¬ Disjoint A e := by
        intro hd
        have hsub': e⊆{x} := by
          intro a ha'
          rcases mem_insert.mp (hs' ha') with h|h
          · exact mem_singleton.mpr h
          · exact (Finset.disjoint_left.mp hd h ha').elim
        have:= card_le_card hsub'
        simp [he] at this
      exact mem_image.mpr ⟨(A,x),mem_product.mpr
        ⟨mem_filter.mpr ⟨ha,hne⟩,hx'⟩,he'.symm⟩
    have hle:= (card_le_card hsub).trans card_image_le
    rw [card_product,he] at hle
    exact hle.trans (Nat.mul_le_mul_right 2 (L77_m83 P Q hp hq e he))
lemma L77_m85 (A B:Block n) (x z:Fin n) (hx: x∉A) (hz: z∉B)
    (hc:A.card = b-1) (hd:B.card = b-1)
    (hb: 6 ≤ b) (hne: insert x A≠insert z B)
    (hsep:A≠B → 4*(A∩B).card≤3*(b-1)) :
    b-1≤4*(star A x \ star B z).card := by
  have h1:= (L77_m38 A x hx).1
  have ht:= card_sdiff_add_card_inter (star A x) (star B z)
  by_cases he: x = z
  · subst z
    have hn:A≠B:= fun h => hne (by rw [h])
    have hs: star A x∩star B x⊆star (A∩B) x := by
      intro a ha
      obtain ⟨ha,ha'⟩:= mem_inter.mp ha
      obtain ⟨hx',hs,hc⟩:= (L77_m38 A x hx).2 a ha
      have hs':= ((L77_m38 B x hz).2 a ha').2.1
      apply Finset.mem_sdiff.mpr
      constructor
      · refine mem_powersetCard.mpr ⟨?_,hc⟩
        intro y hy
        have hy₁:= mem_insert.mp (hs hy)
        have hy₂:= mem_insert.mp (hs' hy)
        simp only [mem_insert,mem_inter]
        tauto
      · intro hh
        exact hx (mem_inter.mp ((mem_powersetCard.mp hh).1 hx')).1
    have hh:= card_le_card hs
    rw [(L77_m38 _ x (fun h => hx (mem_inter.mp h).1)).1] at hh
    have:= hsep hn
    omega
  · have hsub: star A x∩star B z⊆({ {x,z} } : Fam n) := by
      intro a ha
      obtain ⟨ha,ha'⟩:= mem_inter.mp ha
      obtain ⟨hx',_,hc⟩:= (L77_m38 A x hx).2 a ha
      have hz':= ((L77_m38 B z hz).2 a ha').1
      refine mem_singleton.mpr (eq_of_subset_of_card_le ?_ ?_).symm
      · exact Finset.insert_subset hx' (singleton_subset_iff.mpr hz')
      · simp [hc,he]
    have hh:= card_le_card hsub
    rw [card_singleton] at hh
    omega
lemma L77_m86 (P Q:Fam n) (hp: disj P) (hq: disj Q)
    (A:Block n) (hs: (A∈P ∧ ∀ V∈Q, 4*(A∩V).card≤3*(b-1)) ∨
      (A∈Q ∧ ∀ V∈P, 4*(A∩V).card≤3*(b-1))) :
    A∈P∪Q ∧ ∀ V∈P∪Q, A≠V → 4*(A∩V).card≤3*(b-1) := by
  constructor
  · exact mem_union.mpr (hs.imp And.left And.left)
  · intro V hv hne
    rcases hs with h'|h' <;> rcases mem_union.mp hv with hv|hv
    · simp [Finset.disjoint_iff_inter_eq_empty.mp (hp h'.1 hv hne)]
    · exact h'.2 V hv
    · exact h'.2 V hv
    · simp [Finset.disjoint_iff_inter_eq_empty.mp (hq h'.1 hv hne)]
lemma L77_m87 (b:ℕ) (H X:Fam n) (hx:X⊆ordinary b H) :
    tests b H \ (ordinary b H \ X) = exceptional b H∪X ∧
    Disjoint (exceptional b H) X := by
  have ht: exceptional b H⊆tests b H:= filter_subset _ _
  constructor
  · ext i
    have h1: i∈exceptional b H → i∈tests b H:= fun hi => ht hi
    have h2: i∈X → i∈tests b H:= fun hi => (Finset.mem_sdiff.mp (hx hi)).1
    simp only [ordinary,Finset.mem_sdiff,mem_union]
    tauto
  · exact Finset.disjoint_left.mpr fun i hi hx' => (Finset.mem_sdiff.mp (hx hx')).2 hi
def L77_m88 {α β:Type} [DecidableEq α] [DecidableEq β]
    (p:α → ℝ) (E:β → Finset α) (U:Finset α) (sel:β → Prop) (S:Finset β) :=
  let u:= allOn p U
  let q:= fun j => allOn p (E j \ U)
  let r:= ∑ j∈S with sel j, q j
  let s:= ∑ j∈S with ¬ Disjoint (E j) U ∧ ¬ sel j, q j
  let Ls:= ∑ j∈S with sel j, q j *
    (∑ k∈S with k≠j ∧ ¬ Disjoint (E k) (U∪E j), allOn p (E k \ (U∪E j)))
  2*u^2+10*u*(s+r^2+Ls)
lemma L77_m89 {α β:Type} [DecidableEq β] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1)
    (E:β → Finset α) (U:Finset α) (sel:β → Prop)
    {S T:Finset β} (hst:S⊆T) :
    let err:= L77_m88 p E
    err U sel S ≤ err U sel T := by
  intro err
  let q:= fun j => allOn p (E j \ U)
  let r:= fun A => ∑ j∈A with sel j, q j
  let s:= fun A => ∑ j∈A with ¬ Disjoint (E j) U ∧ ¬ sel j, q j
  let Ls:= fun A j => ∑ k∈A with k≠j ∧ ¬ Disjoint (E k) (U∪E j),
    allOn p (E k \ (U∪E j))
  have hpos (R:Finset α) : 0 ≤ allOn p R :=
    prod_nonneg fun a _ => (hp a).1
  have hf (P:β → Prop) [DecidablePred P] : S.filter P⊆T.filter P := by
    intro i hi
    obtain ⟨hi,hp'⟩:= mem_filter.mp hi
    exact mem_filter.mpr ⟨hst hi,hp'⟩
  have hr: r S ≤ r T :=
    sum_le_sum_of_subset_of_nonneg (hf _) fun _ _ _ => hpos _
  have hr': 0 ≤ r S:= sum_nonneg fun _ _ => hpos _
  have hs: s S ≤ s T :=
    sum_le_sum_of_subset_of_nonneg (hf _) fun _ _ _ => hpos _
  have hl (j) : Ls S j≤Ls T j :=
    sum_le_sum_of_subset_of_nonneg (hf _) fun _ _ _ => hpos _
  have hl': (∑ j∈S with sel j, q j*Ls S j) ≤
      ∑ j∈T with sel j, q j*Ls T j := by
    calc
      _≤∑ j∈S with sel j, q j*Ls T j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (hpos _)
      _≤_:= sum_le_sum_of_subset_of_nonneg (hf _) fun _ _ _ =>
        mul_nonneg (hpos _) (sum_nonneg fun _ _ => hpos _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hs (pow_le_pow_left₀ hr' hr 2)) hl')
    (mul_nonneg (by norm_num) (hpos U)))
lemma L77_m90 {α:Type} [DecidableEq α]
    (S R A:Finset α) (ha:A⊆S) (p:Block n → ℝ) (hp: ∀ e, 0 ≤ p e ∧ p e < 1)
    (E:α → Fam n) (sel:α → α → Prop)
    (r:ℝ) (hr: ∀ i j, sel i j → j∈R ∧ i≠j ∧ ¬ Disjoint (E j) (E i))
    (h₁: ∀ i∈A, (∑ j∈S.erase i with sel i j, allOn p (E j \ E i)) ≤ r)
    (h₂: ∀ i∈A, ∀ j, sel i j →
      (∑ k∈R with i≠k ∧ k≠j ∧ ¬ Disjoint (E k) (E i∪E j),
        allOn p (E k \ (E i∪E j))) ≤ r) :
    let u:= fun i => allOn p (E i)
    let J:= fun i k => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn p (E i∪E k) else 0
    let K:= fun i j k => if sel i j ∧ i≠k ∧ k≠j ∧ ¬ Disjoint (E k) (E i∪E j) then
      allOn p (E i∪E j∪E k) else 0
    let c:= fun i => ∑ j∈R with i≠j ∧ ¬ Disjoint (E j) (E i) ∧ ¬ sel i j,
      allOn p (E j \ E i)
    let err:= fun i => L77_m88 p E (E i) (sel i) (S.erase i)
    (∑ i∈A, err i) ≤
      (∑ i∈A, (2*(u i)^2+10*u i*(c i+2*r^2))) +
      10*((∑ k∈S \ R, ∑ i∈A, J i k)+(∑ k∈S \ R, ∑ i∈S, ∑ j∈S, K i j k)) := by
  intro u J K c err
  have hsub: (∑ k∈S \ R, ∑ i∈A, ∑ j∈S, K i j k) ≤
      ∑ k∈S \ R, ∑ i∈S, ∑ j∈S, K i j k := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum_of_subset_of_nonneg ha
    intro i _ _
    apply sum_nonneg
    intro j _
    unfold K
    split
    · exact L77_m65 p hp _
    · exact le_rfl
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hsub) (by norm_num: (0:ℝ)≤10)))
  rw [sum_comm (s:=S \ R),sum_comm (s:=S \ R) (t:=A),
    ← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h3:= L77_m80 S R p hp E sel i (hr i)
  have h4:= L77_m81 S R p hp E sel i r (fun j hj =>
    ⟨(hr i j hj).1,(hr i j hj).2.1⟩) (h₁ i hi) (h₂ i hi)
  have h5:= mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun j _ =>
    L77_m65 p hp _) (h₁ i hi) 2) (L77_m65 p hp (E i))
  dsimp only [err,L77_m88,u,c,J,K] at *
  linarith only [h3,h4,h5]
def L77_m91 {β:Type} [DecidableEq β] (A S:Finset β)
    (α:Type) (p:α → ℝ) (E:β → Finset α) (sel:β → β → Prop) :=
  ∑ i∈A, L77_m88 p E (E i) (sel i) (S.erase i)
lemma L77_m92 (A S:Fam n) (q:Block n → ℝ) (E:Block n → Fam n)
    (sel:Block n → Block n → Prop) :
    L77_m91 A S (Block n) q E sel =
      ∑ i∈A, L77_m88 q E (E i) (sel i) (S.erase i) := by
  have hd:Classical.typeDecidableEq (Block n) = (inferInstance:DecidableEq (Block n)) :=
    Subsingleton.elim _ _
  exact congrArg (fun d => ∑ i∈A, @L77_m88 (Block n) (Block n) d _ q E (E i)
    (sel i) (S.erase i)) hd
def L77_m93 {β:Type} [DecidableEq β] (A S:Finset β)
    (α:Type) (p:α → ℝ) (E:β → Finset α) (sel:β → β → Prop) :=
  let u:= fun i => allOn p (E i)
  let c:= fun i j => if sel i j then allOn p (E i∪E j)-u i*u j else 0
  (∑ i∈A, (-u i + ∑ j∈S \ A, c i j))+(∑ i∈A, ∑ j∈A, c i j)/2
lemma L77_m94 {α β:Type} [Fintype α] [DecidableEq β] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (hloss:BitLoss)
    (S A:Finset β) (hA:A⊆S) (E:β → Finset α)
    (he: ∀ i∈S, (E i).Nonempty) (hu: ∀ i∈A, allOn p (E i)≤1/2)
    (sel:β → β → Prop) (hsym: ∀ i j, sel i j ↔ sel j i) (h0: ∀ i, ¬ sel i i)
    (hd: ∀ i∈A, ∀ j∈S, sel i j → ¬ Disjoint (E j) (E i)) :
    let stat:= L77_m93 A S α p
    let cost:= L77_m91 A S α p
    let C:= fun (T:Finset β) R => ∀ i∈T, ¬ E i⊆R
    |log (probBits p (C S))-log (probBits p (C (S \ A)))-stat E sel| ≤
      cost E sel := by
  intro stat cost C
  let B:= S \ A
  let c:= fun i j => if sel i j then allOn p (E i∪E j) -
    allOn p (E i)*allOn p (E j) else 0
  let z:= fun i => -allOn p (E i) + ∑ j∈B, c i j
  let err:= L77_m88 p E
  let w:= fun i => err (E i) (sel i) (S.erase i)
  have cs: ∀ i j, c i j = c j i := by
    intro i j
    unfold c
    rw [hsym i j, Finset.union_comm (E i), mul_comm (allOn p (E i))]
  have c0: ∀ i, c i i = 0:= fun i => if_neg (h0 i)
  have hb:B∪A = S:= sdiff_union_of_subset hA
  let f:= fun J:Finset β => log (probBits p (C (B∪J)))
  let V:= fun J:Finset β => (∑ i∈J, z i)+(∑ i∈J, ∑ j∈J, c i j)/2
  have hdiff: ∀ i∈A, ∀ J⊆A, i∉J →
      |(f (insert i J)-f J)-(V (insert i J)-V J)| ≤ w i := by
    intro i hi J hJ hn
    have hS:B∪J⊆S:= Finset.union_subset sdiff_subset (hJ.trans hA)
    have hh:= L77_m25 hp hloss (B∪J) E (fun j hj => he j (hS hj))
      (E i) (hu i hi) (sel i) (fun j hj => hd i hi j (hS hj))
    have heq:C (B∪insert i J) = (fun R => C (B∪J) R ∧ ¬ E i⊆R) := by
      funext R
      simp [C, and_comm]
    have hv:V (insert i J)-V J = z i + ∑ j∈J, c i j :=
      L77_m26 J z c cs c0 i hn
    have hsub:B∪J⊆S.erase i := by
      intro j hj
      rcases mem_union.mp hj with h | h
      · obtain ⟨hj',hn'⟩:= Finset.mem_sdiff.mp h
        exact mem_erase.mpr ⟨fun e => hn' (e.symm ▸ hi), hj'⟩
      · exact mem_erase.mpr ⟨fun e => hn (e ▸ h), hA (hJ h)⟩
    have hdis:Disjoint B J := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      exact (Finset.mem_sdiff.mp hj).2 (hJ hk)
    have hc: z i + ∑ j∈J, c i j = -allOn p (E i) +
        ∑ j∈B∪J with sel i j, (allOn p (E i∪E j)-allOn p (E i)*allOn p (E j)) := by
      rw [sum_filter,sum_union hdis,← add_assoc]
    rw [hv,hc]
    unfold f
    rw [heq]
    exact hh.trans (L77_m89 hp E (E i) (sel i) hsub)
  have hh:= L77_m27 A f V w hdiff
  have hf: f ∅ = log (probBits p (C B)):= by simp [f]
  have hv:V ∅ = 0:= by simp [V]
  rw [hf,hv,sub_zero] at hh
  unfold f at hh
  rw [hb] at hh
  exact hh
lemma L77_m95 {α β:Type} [Fintype α] [DecidableEq β] {p:α → ℝ}
    (hp: ∀ e, 0 ≤ p e ∧ p e < 1) (hloss:BitLoss)
    (S A:Finset β) (hA:A⊆S)
    (E F:β → Finset α) (hEF: ∀ i∈S \ A, E i = F i)
    (he: ∀ i∈S, (E i).Nonempty) (hf: ∀ i∈S, (F i).Nonempty)
    (hu: ∀ i∈A, allOn p (E i)≤1/2) (hv: ∀ i∈A, allOn p (F i)≤1/2)
    (sel sel':β → β → Prop)
    (hsym: ∀ i j, sel i j ↔ sel j i) (h0: ∀ i, ¬ sel i i)
    (hd: ∀ i∈A, ∀ j∈S, sel i j → ¬ Disjoint (E j) (E i))
    (hsym': ∀ i j, sel' i j ↔ sel' j i) (h0': ∀ i, ¬ sel' i i)
    (hd': ∀ i∈A, ∀ j∈S, sel' i j → ¬ Disjoint (F j) (F i)) :
    let stat:= L77_m93 A S α p
    let cost:= L77_m91 A S α p
    let Lp:= fun (G:β → Finset α) (T:Finset β) =>
      log (probBits p (fun R => ∀ i∈T, ¬ G i⊆R))
    |Lp F S-Lp E S-(stat F sel' - stat E sel)| ≤ cost F sel' + cost E sel := by
  intro stat cost Lp
  have heq:Lp E (S \ A) = Lp F (S \ A) := by
    unfold Lp
    have hC: (fun R => ∀ i∈S \ A, ¬ E i⊆R) = (fun R => ∀ i∈S \ A, ¬ F i⊆R) := by
      funext R
      apply propext
      constructor
      · intro h i hi
        rw [← hEF i hi]
        exact h i hi
      · intro h i hi
        rw [hEF i hi]
        exact h i hi
    rw [hC]
  have h₁: |Lp E S-Lp E (S \ A)-stat E sel| ≤ cost E sel :=
    L77_m94 hp hloss S A hA E he hu sel hsym h0 hd
  have h₂: |Lp F S-Lp F (S \ A)-stat F sel'| ≤ cost F sel' :=
    L77_m94 hp hloss S A hA F hf hv sel' hsym' h0' hd'
  rw [heq] at h₁
  obtain ⟨hl,hr⟩:= abs_le.mp h₁
  obtain ⟨hl',hr'⟩:= abs_le.mp h₂
  apply abs_le.mpr
  constructor <;> linarith only [hl,hr,hl',hr']
abbrev L77_m96 (p:Block n → ℝ) (a:Block n) :=
  if a∈pairs (univ:Block n) then p a else 0
abbrev L77_m97 (b:ℕ) (H W:Fam n) :=
  (ordinary b H).filter fun U => (free H U∩W).card = 1
lemma L77_m98 (hb: 5 ≤ b) (W:Fam n)
    (D:Finset (Block n × Fin n))
    (hd: ∀ uv∈D, (∃ P:Fam n, inside P \ inside H⊆W ∧
      uv∈stars (b-1) H P) ∧ Disjoint (star uv.1 uv.2) W) :
    let I:= L77_m97 b H W
    let X:= D.image fun uv => insert uv.2 uv.1
    (I∪X)⊆ordinary b H ∧ ∀ U∈I∪X, 2≤(free H U \ W).card := by
  intro I X
  have hk (U) (hu:U∈X) : U∈ordinary b H ∧ (free H U \ W).card = b-1 := by
    obtain ⟨uv,hv,rfl⟩:= mem_image.mp hu
    obtain ⟨⟨P,hw,hp⟩,hs⟩:= hd uv hv
    obtain ⟨h₁,_,h₂⟩:= L77_m39 (by omega: 3 ≤ b) P W hw hp hs
    exact ⟨h₁,h₂⟩
  constructor
  · intro U hu
    rcases mem_union.mp hu with hu | hu
    · exact (mem_filter.mp hu).1
    · exact (hk U hu).1
  · intro U hu
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨ho,hm⟩:= mem_filter.mp hu
      exact L77_m75 hb W U ho hm
    · rw [(hk U hu).2]
      omega
lemma L77_m99 (hb: 6 ≤ b) (W:Fam n) (D:Finset (Block n × Fin n))
    (hd: ∀ uv∈D, (∃ P:Fam n, inside P \ inside H⊆W ∧
      uv∈stars (b-1) H P) ∧ Disjoint (star uv.1 uv.2) W)
    (hsep: ∀ uv∈D, ∀ wz∈D, uv.1≠wz.1 → 4*(uv.1∩wz.1).card≤3*(b-1))
    (p:Block n → ℝ) :
    let I:= L77_m97 b H W
    let X:= D.image fun uv => insert uv.2 uv.1
    let j:= fun T:Fam n =>
      ∑ E∈exceptional b H with ¬ Disjoint (free H E) T, allOn p (free H E∪T)
    (I∪X)⊆ordinary b H ∧ (∀ U∈I∪X, 2≤(free H U \ W).card) ∧
      X.card = D.card ∧
      (∑ U∈X, allOn p (free H U \ W)) = (∑ uv∈D, allOn p (star uv.1 uv.2)) ∧
      (∑ U∈X, j (free H U \ W)) = ∑ uv∈D, j (star uv.1 uv.2) := by
  intro I X j
  obtain ⟨hi,hc⟩:= L77_m98 (by omega: 5 ≤ b) W D hd
  have hcard: ∀ uv∈D, uv.1.card = b-1 ∧ uv.2∉uv.1 := by
    intro uv huv
    obtain ⟨⟨_,_,hs⟩,_⟩:= hd uv huv
    exact ⟨(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2.1⟩
  have hinj:= L77_m45 (by omega: 5 ≤ b-1) D hcard hsep
  have heq (f:Fam n → ℝ) :
      (∑ U∈X, f (free H U \ W)) = ∑ uv∈D, f (star uv.1 uv.2) := by
    unfold X
    rw [sum_image hinj]
    apply sum_congr rfl
    intro uv huv
    obtain ⟨⟨P,hw,hs⟩,hdis⟩:= hd uv huv
    exact congrArg f (L77_m39 (by omega: 3 ≤ b) P W hw hs hdis).2.1
  exact ⟨hi,hc,card_image_of_injOn hinj,heq (allOn p),heq j⟩
lemma L77_m100 (b:ℕ) (H W X:Fam n) :
    let I:= L77_m97 b H W
    let J:= (ordinary b H \ (I∪X)).filter fun U => ¬ Disjoint (free H U) W
    ∀ U∈J, U∈ordinary b H \ X ∧ 2≤(free H U∩W).card := by
  intro I J U hu
  obtain ⟨hm,hd⟩:= mem_filter.mp hu
  obtain ⟨ho,hn⟩:= Finset.mem_sdiff.mp hm
  have h₀:U∉X:= fun h => hn (mem_union.mpr (Or.inr h))
  have h₁: (free H U∩W).card≠1 :=
    fun h => hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ho,h⟩)))
  obtain ⟨e,he,hf⟩:= not_disjoint_iff.mp hd
  have h₂: 0 < (free H U∩W).card :=
    card_pos.mpr ⟨e,mem_inter.mpr ⟨he,hf⟩⟩
  exact ⟨Finset.mem_sdiff.mpr ⟨ho,h₀⟩,by omega⟩
lemma L77_m101 (W X:Fam n) (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (Z:Fam n) (hz:Z⊆W) :
    let I:= L77_m97 b H W
    let A:= I∪X
    let E:= fun i => if i∈A then free H i \ Z else free H i
    (∀ i, E i⊆free H i) ∧
    (∀ i∈ordinary b H \ X, (free H i \ E i).card≤1) ∧
    (∀ i∈I, i∉X ∧ E i = free H i \ Z) ∧
    (∀ i∈X, E i = free H i \ Z) := by
  intro I A E
  refine ⟨fun i => ?_,?_,?_,fun i hi => if_pos (mem_union_right I hi)⟩
  · unfold E
    split
    · exact sdiff_subset
    · exact Finset.Subset.refl _
  · intro i hi
    unfold E
    split
    · rename_i ha
      have hm:= (mem_filter.mp ((mem_union.mp ha).resolve_right
        (Finset.mem_sdiff.mp hi).2)).2
      refine (card_le_card ?_).trans hm.le
      intro a ha
      obtain ⟨hf,hh⟩:= Finset.mem_sdiff.mp ha
      exact mem_inter.mpr ⟨hf,hz (Classical.byContradiction fun ht =>
        hh (Finset.mem_sdiff.mpr ⟨hf,ht⟩))⟩
    · simp
  · intro i hi
    have hm:= (mem_filter.mp hi).2
    exact ⟨fun hx => by have:= hX i hx; omega,if_pos (mem_union_left _ hi)⟩
lemma L77_m102 (b:ℕ) (H W:Fam n) :
    let I:= L77_m97 b H W
    let v:= fun i => fair (free H i)
    let R:= fun T:Fam n =>
      fair T*(-1+((T.card:ℝ)-(T∩W).card/2)*theta n b)
    (∑ i∈I, R (free H i \ W))-(∑ i∈I, R (free H i)) =
      (∑ i∈I, v i)*(-1+(d b-1.5)*theta n b) -
      (∑ i∈I, v i*((pairs i∩inside H).card:ℝ))*theta n b := by
  intro I v R
  rw [← sum_sub_distrib,sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨ho,hm⟩:= mem_filter.mp hi
  have hc: ((free H i \ W).card:ℝ)+1 = (free H i).card := by
    have hh:= card_sdiff_add_card_inter (free H i) W
    rw [hm] at hh
    exact_mod_cast hh
  have hc': ((free H i).card:ℝ)+(pairs i∩inside H).card = d b := by
    have hh:= card_sdiff_add_card_inter (pairs i) (inside H)
    rw [show (pairs i).card = b.choose 2 by
      rw [pairs, card_powersetCard,(L77_m63 ho).1]] at hh
    unfold d free
    exact_mod_cast hh
  have hv:= L77_m70 (show free H i \ W⊆free H i from sdiff_subset)
  rw [show free H i \ (free H i \ W) = free H i∩W by ext; simp,hm,
    show pwr 1 = 2 by norm_num [pwr]] at hv
  unfold R v
  rw [hv,hm,show (free H i \ W)∩W = ∅ by ext; simp,Nat.cast_one,card_empty,
    Nat.cast_zero,← hc',← hc]
  ring
abbrev L77_m103 (G:Block n → Prop) (T:Block n → Fam n) (i j:Block n) :=
  i≠j ∧ G i ∧ G j ∧ (i∩j).card = 2 ∧ ¬ Disjoint (T j) (T i)
lemma L77_m104 (hb: b ≤ n) (hn: 0 < (n:ℝ)) (j:ℕ) (hj: j+1 ≤ b) :
    ((n-(j+1)).choose (b-(j+1)):ℝ)≤((n-j).choose (b-j):ℝ)*((b:ℝ)/n) := by
  have hrel:= Nat.choose_mul (n:= n-j) (k:= b-j) (s:= 1) (by omega)
  rw [Nat.choose_one_right,Nat.choose_one_right,
    Nat.sub_sub,Nat.sub_sub] at hrel
  let N:= ((n-j).choose (b-j):ℝ)
  let M:= ((n-(j+1)).choose (b-(j+1)):ℝ)
  have he:N*((b:ℝ)-j) = ((n:ℝ)-j)*M := by
    unfold N M
    rw [← Nat.cast_sub (Nat.le_of_succ_le hj),← Nat.cast_sub ((Nat.le_of_succ_le hj).trans hb)]
    exact_mod_cast hrel
  have hbn: (b:ℝ) ≤ n:= Nat.cast_le.mpr hb
  have hjn: (j:ℝ) < n:= by exact_mod_cast (show j < n from hj.trans hb)
  have hN: 0≤N:= Nat.cast_nonneg _
  change M≤N*((b:ℝ)/n)
  rw [← mul_div_assoc]
  have hpos: 0 < (n:ℝ)-j:= sub_pos.mpr hjn
  have he':M = N*((b:ℝ)-j)/((n:ℝ)-j) := by
    symm
    apply (div_eq_iff hpos.ne').mpr
    rw [he,mul_comm]
  rw [he']
  apply (div_le_div_iff₀ hpos hn).mpr
  have h₂:= mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg (α:= ℝ) j)) hN
  linarith only [h₂]
lemma L77_m105 (hn: 6 ≤ n) (hb: 4 ≤ b) (hbn: b ≤ n) :
    let N:= fun i => ((n-i).choose (b-i):ℝ)
    let t:= 2*(b:ℝ)/n
    N 3≤N 2*t ∧ N 4≤N 2*t^2 := by
  intro N t
  have hn0: 0 < (n:ℝ):= by exact_mod_cast (by omega: 0 < n)
  have hstep (i:ℕ) (hi: i≤3) : N (i+1)≤N i*t := by
    refine (L77_m104 hbn hn0 i ((Nat.succ_le_succ hi).trans hb)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
        one_le_two) hn0.le) (Nat.cast_nonneg _)
  have ht: 0 ≤ t:= by unfold t; positivity
  have h₃:= hstep 2 (by norm_num)
  refine ⟨h₃, (hstep 3 (by norm_num)).trans ?_⟩
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ ht
lemma L77_m106 (hb: b ≤ n) (hn: 0 < (n:ℝ)) (j:ℕ) (hj: j ≤ b) :
    ((n-j).choose (b-j):ℝ)≤(n.choose b:ℝ)*((b:ℝ)/n)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    exact (L77_m104 hb hn j hj).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hj)) (by positivity))
lemma L77_m107 (hb: b ≤ n) (hn: 0 < (n:ℝ)) (R:Block n) (S:Fam n)
    (hs: ∀ U∈S, U.card = b ∧ R⊆U) :
    (S.card:ℝ)≤(n.choose b:ℝ)*((b:ℝ)/n)^R.card := by
  by_cases hr:R.card ≤ b
  · have hsub:S⊆(((univ:Block n).powersetCard b).filter fun U => R⊆U) :=
      fun U hu => mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,(hs U hu).1⟩,(hs U hu).2⟩
    have hc:= card_le_card hsub
    rw [L77_m29 _ _ _ (Finset.subset_univ _) hr,card_univ,Fintype.card_fin] at hc
    exact (Nat.cast_le.mpr hc).trans (L77_m106 hb hn _ hr)
  · have he:S = ∅:= eq_empty_iff_forall_notMem.mpr fun U hu =>
      hr ((card_le_card (hs U hu).2).trans (hs U hu).1.le)
    simpa [he] using (show (0:ℝ)≤(n.choose b:ℝ)*((b:ℝ)/n)^R.card by positivity)
lemma L77_m108 {P:Fam n} (hp:Legal b H M K r P) :
    disj P ∧ (∀ U∈P, 1≤U.card ∧ U.card ≤ b-1) ∧
    (∑ U∈P, U.card) ≤ n ∧
    ∀ i∈Finset.Icc 1 (b-1), (P.filter fun U => U.card = i).card = r i := by
  obtain ⟨_,R,_,hm⟩:= hp
  simp only [shapes,bins,mem_filter] at hm
  obtain ⟨hd,_,_,hs⟩:= hm.1.2
  refine ⟨hd,hs,?_,hm.2⟩
  have heq: (unionV P).card = ∑ U∈P, U.card:= card_biUnion (t:= id) hd
  have hl:= card_le_card (Finset.subset_univ (unionV P))
  rwa [card_univ,Fintype.card_fin,heq] at hl
lemma L77_m109 (P:Fam n) (hp:Legal b H M K r P) :
    2*(inside P \ inside H).card ≤ b*n ∧
    ∀ x:Fin n, ((inside P \ inside H).filter (fun a => x∈a)).card ≤ b := by
  obtain ⟨hd,hs,hsum,_⟩:= L77_m108 hp
  constructor
  · have hle: (inside P \ inside H).card≤∑ U∈P, (pairs U).card :=
      (card_le_card sdiff_subset).trans card_biUnion_le
    refine (Nat.mul_le_mul_left 2 hle).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left b hsum)
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro U hu
    rw [pairs, card_powersetCard, Nat.choose_two_right]
    have h₁:U.card-1 ≤ b:= (Nat.sub_le _ _).trans ((hs U hu).2.trans (Nat.sub_le _ _))
    have h₂: 2*(U.card*(U.card-1)/2)≤U.card*(U.card-1):= by omega
    rw [mul_comm b]
    exact h₂.trans (Nat.mul_le_mul_left _ h₁)
  · intro x
    let T:= (inside P \ inside H).filter fun a => x∈a
    by_cases ht:T.Nonempty
    · obtain ⟨a,ha⟩:= ht
      obtain ⟨ha,hx⟩:= mem_filter.mp ha
      obtain ⟨U,hu,hpa⟩:= mem_biUnion.mp (Finset.mem_sdiff.mp ha).1
      have hxU: x∈U:= (mem_powersetCard.mp hpa).1 hx
      have hsub:T⊆(U.powersetCard 2).filter fun V => ({x} : Block n)⊆V := by
        intro e he
        obtain ⟨he,he'⟩:= mem_filter.mp he
        obtain ⟨V,hv,hpv⟩:= mem_biUnion.mp (Finset.mem_sdiff.mp he).1
        have hxV: x∈V:= (mem_powersetCard.mp hpv).1 he'
        have heq:V = U := by
          by_contra hne
          exact Finset.disjoint_left.mp (hd hv hu hne) hxV hxU
        subst V
        exact mem_filter.mpr ⟨hpv, by simp [he']⟩
      have hh:= card_le_card hsub
      rw [L77_m29 _ _ _ (by simp [hxU]) (by simp),card_singleton] at hh
      change T.card ≤ b
      norm_num at hh
      have:= (hs U hu).2
      omega
    · change T.card ≤ b
      simp [not_nonempty_iff_eq_empty.mp ht]
lemma L77_m110 (P Q:Fam n) (hp:Legal b H M K r P) (hq:Legal b H M K r Q) :
    let W:= (inside P \ inside H)∪(inside Q \ inside H)
    W.card ≤ b*n ∧ ∀ x:Fin n, (W.filter fun a => x∈a).card≤2*b := by
  intro W
  obtain ⟨hp',hd⟩:= L77_m109 P hp
  obtain ⟨hq',he⟩:= L77_m109 Q hq
  constructor
  · unfold W
    exact (card_union_le _ _).trans (by omega)
  · intro x
    unfold W
    rw [filter_union]
    exact (card_union_le _ _).trans (by have:= hd x; have:= he x; omega)
lemma L77_m111 (hb: 3 ≤ b) (P Q:Fam n) (hp:Legal b H M K r P) :
    let c:= b-1
    let A:= P.filter fun U => U.card = c ∧ Disjoint (pairs U) (inside H) ∧
      ∀ V∈Q, 4*(U∩V).card≤3*c
    (r c:ℝ)≤A.card+powN n (55/100)+bigJ c P Q := by
  intro c A
  have ha:= hp.1
  have hd:= (L77_m108 hp).1
  have hc: (P.filter fun U => U.card = c).card = r c :=
    (L77_m108 hp).2.2.2 c (mem_Icc.mpr ⟨by unfold c; omega, le_rfl⟩)
  let T:= P.filter fun U => ¬ Disjoint (pairs U) (inside H)
  let B:= P.filter fun U => ∃ V∈Q, 3*c < 4*(U∩V).card
  have hsub: (P.filter fun U => U.card = c)⊆A∪T∪B := by
    intro U hu
    obtain ⟨hu,hcard⟩:= mem_filter.mp hu
    by_cases hm:Disjoint (pairs U) (inside H)
    · by_cases hs: ∀ V∈Q, 4*(U∩V).card≤3*c
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_filter.mpr ⟨hu,hcard,hm,hs⟩))))
      · push Not at hs
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,hs⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_filter.mpr ⟨hu,hm⟩))))
  have hs: r c≤A.card+T.card+B.card := by
    rw [← hc]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (by have:= card_union_le A T; omega))
  have hle: (r c:ℝ)≤(A.card:ℝ)+T.card+B.card:= by exact_mod_cast hs
  have ht: (T.card:ℝ) ≤ powN n (55/100):= (L77_m40 H P hd).trans ha.2.1
  have hj: (B.card:ℝ) ≤ bigJ c P Q:= L77_m41 c P Q
  exact hle.trans (add_le_add (add_le_add le_rfl ht) hj)
lemma L77_m112 (P:Fam n) (hp:Legal b H M K r P) : P.card ≤ n := by
  obtain ⟨_,hs,hc,_⟩:= L77_m108 hp
  simpa using (sum_le_sum (s:=P) (fun U hu => (hs U hu).1)).trans hc
lemma L77_m113 (hb: 3 ≤ b) (hr:RegularB b y H) (P Q W:Fam n)
    (hp:Legal b H M K r P)
    (hW: ∀ e∈W, e.card = 2) (hw: ∀ x:Fin n, num W (fun e => x∈e)≤2*(b:ℝ)) :
    let c:= b-1
    let A:= P.filter fun U => U.card = c ∧ Disjoint (pairs U) (inside H) ∧
      ∀ V∈Q, 4*(U∩V).card≤3*c
    let ok:= fun (U:Block n) (x:Fin n) => x∉U ∧ Disjoint (star U x) (inside H) ∧ Disjoint (star U x) W
    let T:= (A ×ˢ (univ:Block n)).filter fun uv => ok uv.1 uv.2
    let D:= powN n (max 0 y+1/10000)
    T⊆stars c H P ∧ (∀ uv∈T, Disjoint (star uv.1 uv.2) W) ∧
      T.card ≤ r c*n ∧ r c ≤ n ∧
      (r c:ℝ)*n≤T.card+((powN n (55/100)+bigJ c P Q)*n +
        n*(c:ℝ)*(1+2*(D+2*b))) := by
  intro c A ok T D
  have hA:A⊆P:= filter_subset _ _
  have hak (U) (hu:U∈A) : U.card = c ∧ Disjoint (pairs U) (inside H) :=
    ⟨(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2.1⟩
  have hc: (P.filter fun U => U.card = c).card = r c := by
    exact (L77_m108 hp).2.2.2 c (mem_Icc.mpr ⟨by unfold c; omega,le_rfl⟩)
  have hh:A.card ≤ r c := by
    rw [← hc]
    exact card_le_card fun U hu => mem_filter.mpr ⟨hA hu,(hak U hu).1⟩
  have hm: r c ≤ n := by
    rw [← hc]
    exact (card_le_card (filter_subset _ _)).trans (L77_m112 P hp)
  have hF: ∀ e∈inside H, e.card = 2 := by
    intro e he
    obtain ⟨U,_,he⟩:= mem_biUnion.mp he
    exact (mem_powersetCard.mp he).2
  refine ⟨?_,?_,?_,hm,?_⟩
  · intro uv huv
    obtain ⟨hprod,hx,hf,_⟩:= mem_filter.mp huv
    obtain ⟨hu,hv⟩:= mem_product.mp hprod
    obtain ⟨hsize,hdis⟩:= hak _ hu
    refine mem_filter.mpr
      ⟨mem_product.mpr ⟨hA hu,hv⟩,hsize,hx,Finset.disjoint_left.mpr ?_⟩
    intro e he hf'
    by_cases hi: e∈pairs uv.1
    · exact Finset.disjoint_left.mp hdis hi hf'
    · exact Finset.disjoint_left.mp hf (Finset.mem_sdiff.mpr ⟨he,hi⟩) hf'
  · exact fun _ h => (mem_filter.mp h).2.2.2
  · have ht:T.card≤(A ×ˢ (univ:Block n)).card :=
      card_le_card (filter_subset _ _)
    rw [card_product,card_univ,Fintype.card_fin] at ht
    exact ht.trans (Nat.mul_le_mul_right _ hh)
  · let f:= fun U => (((univ:Block n).filter (ok U)).card:ℝ)
    let m:= (c:ℝ)*(1+2*(D+2*b))
    have hlow (U) (hu:U∈A) : (n:ℝ) ≤ f U+m := by
      have h:= L77_m43 (inside H) W D (2*b) hF hW hr.1 hw U
      try dsimp only at h
      rw [(hak _ hu).1] at h
      unfold f m ok
      convert h using 1
    have ht: (T.card:ℝ) = ∑ U∈A, f U := by
      unfold T f
      convert L77_m44 A ok using 1 <;> congr!
    have hsum: (∑ _U∈A, (n:ℝ))≤∑ U∈A, (f U+m) :=
      sum_le_sum hlow
    rw [sum_add_distrib, ← ht, sum_const, sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at hsum
    have hD: 0≤D:= rpow_nonneg (Nat.cast_nonneg _) _
    have hle: (A.card:ℝ)*m≤(n:ℝ)*m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hh.trans hm)) (by unfold m; positivity)
    have hr': (r c:ℝ)≤A.card+powN n (55/100)+bigJ c P Q:= L77_m111 hb P Q hp
    have hmul:= mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α:= ℝ) n)
    unfold m at hle hsum
    linarith only [hmul,hle,hsum]
lemma L77_m114 (P Q:Fam n) (hp:Legal b H M K r P)
    (hq:Q = ∅ ∨ Legal b H M K r Q) :
    let W:= (inside P \ inside H)∪(inside Q \ inside H)
    (∀ e∈W, e.card = 2) ∧ ∀ x:Fin n, num W (fun e => x∈e)≤2*(b:ℝ) := by
  intro W
  have hs (A:Fam n) (e) (he: e∈inside A \ inside H) : e.card = 2 := by
    obtain ⟨U,_,he⟩:= mem_biUnion.mp (Finset.mem_sdiff.mp he).1
    exact (mem_powersetCard.mp he).2
  constructor
  · intro e he
    exact (mem_union.mp he).elim (hs P e) (hs Q e)
  · intro x
    have hc: (W.filter fun e => x∈e).card≤2*b := by
      rcases hq with hq | hq
      · subst Q
        have ht:= (L77_m109 P hp).2 x
        simpa [W,inside] using (ht.trans (by omega: b≤2*b))
      · exact (L77_m110 P Q hp hq).2 x
    unfold num
    have h: (((W.filter fun e => x∈e).card):ℝ)≤2*(b:ℝ):= by exact_mod_cast hc
    convert h using 1
    congr!
lemma L77_m115 (hb: 2 ≤ b) (P:Fam n) (hp:Legal b H M K r P)
    (U:Block n) (hu:U∈ordinary b H)
    (hpart: ∃ V∈P, V.card = b-1 ∧ V⊆U) :
    b-1≤(free H U \ (inside P \ inside H)).card+1 := by
  have hd: disj P:= (L77_m108 hp).1
  obtain ⟨V,hv,hv',hs⟩:= hpart
  obtain ⟨ht,he⟩:= Finset.mem_sdiff.mp hu
  have hc:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
  obtain ⟨x,hx,hx'⟩:= exists_mem_notMem_of_card_lt_card (by omega:V.card < U.card)
  have hvx: insert x V⊆U := by
    intro v ht'
    rcases mem_insert.mp ht' with rfl|ht'
    · exact hx
    · exact hs ht'
  have h1: ¬ 2≤(pairs U∩inside H).card :=
    fun h' => he (mem_filter.mpr ⟨ht,h'⟩)
  have heq:= L77_m38 V x hx'
  have hsub: star V x⊆(free H U \ (inside P \ inside H))∪(pairs U∩inside H) := by
    intro e hem
    obtain ⟨hxe,hsub,hcard⟩:= heq.2 e hem
    have he': e∈pairs U :=
      mem_powersetCard.mpr ⟨fun _ ha => hvx (hsub ha),hcard⟩
    by_cases hf: e∈inside H
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨he',hf⟩))
    refine mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨he',hf⟩,?_⟩))
    intro hW
    obtain ⟨A,hA,heA⟩:= mem_biUnion.mp (Finset.mem_sdiff.mp hW).1
    have hea:= (mem_powersetCard.mp heA).1
    have hne:A≠V:= fun h => hx' (h ▸ hea hxe)
    have hdis:Disjoint A V:= hd hA hv hne
    have hsing: e⊆{x} := by
      intro a ha
      exact mem_singleton.mpr ((mem_insert.mp (hsub ha)).resolve_right
        (Finset.disjoint_left.mp hdis (hea ha)))
    have hle:= card_le_card hsing
    rw [hcard,card_singleton] at hle
    omega
  have hle:= (card_le_card hsub).trans (card_union_le _ _)
  rw [heq.1,hv'] at hle
  omega
lemma L77_m116 (P:Fam n) (hp:Legal b H M K r P) (V:Block n) (hv:V∈P)
    (U:Block n) (hu:U∈ordinary b H) :
    let t:= (U∩V).card
    t*(b-t)≤(free H U \ (inside P \ inside H)).card+1 := by
  intro t
  let B:= (univ:Block n) \ V
  have hd: disj P:= (L77_m108 hp).1
  have hT: inside P⊆pairs V∪pairs B := by
    intro e he
    obtain ⟨A,hA,he'⟩:= mem_biUnion.mp he
    by_cases h:A = V
    · subst A
      exact mem_union.mpr (Or.inl he')
    obtain ⟨hs,hc⟩:= mem_powersetCard.mp he'
    refine mem_union.mpr (Or.inr (mem_powersetCard.mpr ⟨?_,hc⟩))
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp
      (show Disjoint A V from hd hA hv h) (hs ha)⟩
  have hz:U∩(V∪B) = U := by
    ext a
    by_cases h: a∈V <;> simp [B,h]
  have ha:U∩(V \ B) = U∩V := by
    ext a
    by_cases h: a∈V <;> simp [B,h]
  have hb:U∩(B \ V) = U \ V := by
    ext a
    by_cases h: a∈V <;> simp [B,h]
  have hl:= L77_m52 U V B (inside P) hT
  dsimp only at hl
  rw [hz,ha,hb] at hl
  obtain ⟨ht,he⟩:= Finset.mem_sdiff.mp hu
  have hc:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
  have hc':= card_sdiff_add_card_inter U V
  rw [show (U \ V).card = b-(U∩V).card by omega] at hl
  have hpairs: (pairs U).card = U.card.choose 2:= card_powersetCard _ _
  have hc'':= card_sdiff_add_card_inter (pairs U) (inside P)
  have h1: ¬ 2≤(pairs U∩inside H).card :=
    fun h' => he (mem_filter.mpr ⟨ht,h'⟩)
  have hsub: pairs U \ inside P ⊆
      (free H U \ (inside P \ inside H))∪(pairs U∩inside H) := by
    intro e he'
    obtain ⟨hm,hn⟩:= Finset.mem_sdiff.mp he'
    by_cases hf: e∈inside H
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hm,hf⟩))
    exact mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hm,hf⟩,fun h' => hn (Finset.mem_sdiff.mp h').1⟩))
  have hle:= (card_le_card hsub).trans (card_union_le _ _)
  unfold t
  omega
lemma L77_m117 (P:Fam n) (hp:Legal b H M K r P) (U:Block n)
    (hlarge: ∃ V∈P, 4*b≤5*(U∩V).card)
    (hn: ¬ ∃ V∈P, V.card = b-1 ∧ V⊆U) :
    ∃ V∈P, 4*b≤5*(U∩V).card ∧ (U∩V).card+2 ≤ b := by
  obtain ⟨V,hv,hv'⟩:= hlarge
  refine ⟨V,hv,hv',?_⟩
  have hs:= (L77_m108 hp).2.1
  obtain ⟨hl,hu⟩:= hs V hv
  have hsub:U∩V⊆V:= Finset.inter_subset_right
  have hcard:= card_le_card hsub
  by_contra! ht
  have heq:U∩V = V:= eq_of_subset_of_card_le hsub (by omega)
  apply hn
  refine ⟨V,hv,by omega,?_⟩
  exact fun i hi => (mem_inter.mp (show i∈U∩V by rwa [heq])).1
lemma L77_m118 {Q:Fam n} (P:Fam n) (hp:Q = ∅ ∨ Legal b H M K r Q)
    (hP:Legal b H M K r P) :
    disj P ∧ disj Q ∧ (P∪Q).card≤2*n := by
  have hh (S) (hs:Legal b H M K r S) : disj S:= (L77_m108 hs).1
  refine ⟨hh P hP,?_⟩
  have hc:= L77_m112 P hP
  rcases hp with rfl|hp
  · exact ⟨by simp [disj],by simp; omega⟩
  · have hc':= L77_m112 Q hp
    exact ⟨hh Q hp,(card_union_le P Q).trans (by omega)⟩
section
variable (hn: cutoff ≤ n)
include hn
lemma L77_m119 :
    0 < (n:ℝ) ∧ (10:ℝ)^14 ≤ log n := by
  have hi (f:ℕ → ℕ) (hf: ∀ m, m ≤ f m) (x l:ℕ) : x ≤ f^[l] x := by
    induction l with
    | zero => exact le_rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hf _)
  have hb (x:ℕ) : 2^(2^x)≤(fun m:ℕ => 2^m)^[5] x := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact hi (fun m => 2^m) (fun _ => Nat.lt_two_pow_self.le) (2^(2^x)) 3
  have hn': 2^(2^50) ≤ n := by
    have hx: (2:ℕ)^50≤2^10000 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num: 1≤(2:ℕ)) hx).trans ((hb 10000).trans hn)
  have hr:= (Nat.cast_le (α:= ℝ)).mpr hn'
  rw [Nat.cast_pow, Nat.cast_ofNat] at hr
  refine ⟨(pow_pos (zero_lt_two: (0:ℝ) < 2) _).trans_le hr,?_⟩
  have h:= log_le_log (pow_pos (zero_lt_two: (0:ℝ) < 2) _) hr
  rw [log_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith [log_two_gt_d9]
lemma L77_m120: 1 < (n:ℝ) := by
  obtain ⟨hpos,hlog⟩:= L77_m119 hn
  by_contra! hle
  have h:= log_le_log hpos hle
  rw [log_one] at h
  linarith [log_two_gt_d9]
lemma L77_m121: (10:ℝ)^14 ≤ log n:= (L77_m119 hn).2
lemma L77_m122 :
    1≤L n ∧ log (1000*L n) ≤ log n/100000000000 := by
  have h:= L77_m121 hn
  have hp:= log_two_gt_d9
  have hq:= log_two_lt_d9
  have hpos: 0 < log 2:= by linarith
  have hx: 1≤L n:= (le_div_iff₀ hpos).mpr (by linarith)
  have hu:L n≤2*log n := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  refine ⟨hx, ?_⟩
  have hx': 0 < 1000*L n:= by linarith
  have h2: 0 < (2:ℝ)^50:= by positivity
  have he:= log_le_sub_one_of_pos (div_pos hx' h2)
  rw [log_div hx'.ne' h2.ne', log_pow] at he
  norm_num at he
  linarith
lemma L77_m123: (L n)^6/n < (1:ℝ)/2 := by
  obtain ⟨hn0,hlog⟩:= L77_m119 hn
  obtain ⟨hl,hb⟩:= L77_m122 hn
  have hL: 0 < L n:= lt_of_lt_of_le zero_lt_one hl
  have hb':= (log_le_log hL (show L n≤1000*L n by linarith)).trans hb
  apply (log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [log_div (by positivity) hn0.ne',log_pow,Nat.cast_ofNat,
      log_div one_ne_zero (by norm_num),log_one]
  linarith only [hb',hlog,log_two_lt_d9]
lemma L77_m124 (p:Block n → ℝ)
    (hp: ∀ e, |p e-1/2|≤(L n)^6/n) :
    ∀ e, 0≤(if e∈pairs (univ:Block n) then p e else 0) ∧
      (if e∈pairs (univ:Block n) then p e else 0) < 1 := by
  intro e
  obtain ⟨h₁,h₂⟩:= abs_le.mp (hp e)
  have h:= L77_m123 hn
  split <;> constructor <;> linarith
lemma L77_m125 (he: (fibers b H).Nonempty) (p:Block n → ℝ)
    (hp: ∀ e, |p e-1/2|≤(L n)^6/n) : 0 < avoidMass b H ∅ p := by
  rw [L77_m6]
  apply L77_m9 (L77_m124 hn p hp)
  intro U hU hsub
  obtain ⟨a,ha⟩:= L77_m7 he U hU
  exact notMem_empty a (hsub (Finset.mem_sdiff.mpr ⟨ha,notMem_empty a⟩))
lemma L77_m126 :
    (1000*L n)^8 ≤ powN n 0.001 := by
  obtain ⟨hl,hlog⟩:= L77_m122 hn
  have hp:= (L77_m119 hn).1
  have hL: 0 < L n:= zero_lt_one.trans_le hl
  unfold powN
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,Nat.cast_ofNat,log_rpow hp]
  linarith only [hlog,L77_m121 hn]
lemma L77_m127 :
    128*powN n (-1/10) ≤ eps n/100 := by
  have hx:= L77_m121 hn
  have hp:= (L77_m119 hn).1
  have hl: 0 < log n:= by linarith
  have he: eps n/100 = 1/(10000*log n) := by
    have h: 1/log n≤1/100:= (div_le_iff₀ hl).mpr (by linarith)
    unfold eps err
    rw [min_eq_right h]
    ring
  have hlog:= log_le_rpow_div hp.le (by norm_num: (0:ℝ) < 1/20)
  have hsmall: 25600000≤(n:ℝ)^((1:ℝ)/20):= by linarith
  have hb: 1280000*log n≤(n:ℝ)^((1:ℝ)/10) := by
    rw [show (1:ℝ)/10 = 1/20+1/20 by norm_num, rpow_add hp]
    linarith only [hlog, mul_le_mul_of_nonneg_right hsmall
      (rpow_pos_of_pos hp ((1:ℝ)/20)).le]
  rw [he]
  unfold powN
  rw [show (-1:ℝ)/10 = -(1/10) by norm_num, rpow_neg hp.le,
      ← one_div, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (rpow_pos_of_pos hp _) (by positivity)).mpr
  linarith
lemma L77_m128 :
    16*powN n (-1/10)≤1/2 := by
  have h:= L77_m127 hn
  have he: eps n/100≤(1:ℝ)/100/100/100 :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by norm_num)
  linarith
lemma L77_m129 (d a t s z e:ℝ)
    (hd: |d+s+z| ≤ powN n (-1/10)) (ha: a≤85*powN n (-1/10))
    (ht: -32*powN n (-1/10) ≤ t)
    (hs: |s-e|≤3*powN n (-44/100)) :
    d+a≤-z-e+eps n/100 ∧ -z-e-eps n/100 ≤ d-a+t := by
  have h₄: powN n (-44/100) ≤ powN n (-1/10) :=
    rpow_le_rpow_of_exponent_le (L77_m120 hn).le (by norm_num)
  have h₅: 0 ≤ powN n (-1/10):= rpow_nonneg (Nat.cast_nonneg _) _
  have hε:= L77_m127 hn
  obtain ⟨h₀,h₁⟩:= abs_le.mp hd
  obtain ⟨h₂,h₃⟩:= abs_le.mp hs
  constructor <;> linarith only [hε,h₀,h₁,h₂,h₃,h₄,h₅,ha,ht]
lemma L77_m130 (d a s z e J:ℝ)
    (hd: |d+s+z| ≤ powN n (-1/10)) (ha: a≤85*powN n (-1/10))
    (hs: |s-2*e|≤6*powN n (-44/100)+J*powN n (-9/10)) :
    d+a≤-z-2*e+J*powN n (-9/10)+eps n/100 := by
  have h₄: powN n (-44/100) ≤ powN n (-1/10) :=
    rpow_le_rpow_of_exponent_le (L77_m120 hn).le (by norm_num)
  have h₅: 0 ≤ powN n (-1/10):= rpow_nonneg (Nat.cast_nonneg _) _
  linarith only [L77_m127 hn,(abs_le.mp hd).2,(abs_le.mp hs).1,h₄,h₅,ha]
lemma L77_m131 {a c:ℝ} (ha: a ≤ c) :
    powN n a ≤ powN n c :=
  rpow_le_rpow_of_exponent_le (L77_m120 hn).le ha
lemma L77_m132 (a c:ℝ) :
    powN n a*powN n c = powN n (a+c) :=
  (rpow_add (L77_m119 hn).1 a c).symm
end
section
variable (hn: cutoff ≤ n) (h:Dense n b y)
include hn h
lemma L77_m133 :
    2*(n:ℝ)/pwr (b-1) ≤ powN n (-99/100) := by
  obtain ⟨hpos,hlog⟩:= L77_m119 hn
  obtain ⟨hl,hx⟩:= L77_m122 hn
  have hp:= log_two_gt_d9
  have hq:= log_two_lt_d9
  have h2: 0 < log 2:= by linarith
  have hlogL: log (L n) ≤ log n/100000000000 :=
    (log_le_log (show 0 < L n by linarith) (show L n≤1000*L n by linarith)).trans hx
  have hb: (b:ℝ)-1≤↑(b-1:ℕ) := by
    by_cases h1: 1 ≤ b
    · rw [Nat.cast_sub h1, Nat.cast_one]
    · have h0: b = 0:= by omega
      subst b
      norm_num
  have hg: g n*log 2 = 2*log n-2*log (L n)-2*log 2 := by
    unfold g
    rw [show L n = log n/log 2 from rfl]
    field_simp
  have hb': (g n-6)*log 2≤↑(b-1:ℕ)*log 2 :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h.1).1]) h2.le
  unfold powN pwr
  have hd: 0 < (2:ℝ)^(b-1):= by positivity
  apply (log_le_log_iff (div_pos (mul_pos (by norm_num) hpos) hd)
    (rpow_pos_of_pos hpos _)).mp
  rw [log_div (by positivity) hd.ne', log_mul (by norm_num) hpos.ne',
    log_pow, log_rpow hpos]
  linarith
lemma L77_m134 :
    (b:ℝ)≤3*L n := by
  have hlog:= L77_m121 hn
  have h3:= log_two_lt_d9
  have h₂:= log_two_gt_d9
  have hl: 10000≤L n :=
    (le_div_iff₀ (show 0 < log 2 by linarith)).mpr (by linarith)
  have hx: 0≤2*log (L n)/log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (by linarith)
  have hb:= (abs_le.mp h.1).2
  unfold g at hb
  linarith
lemma L77_m135
    (F:Fam n) (hf: (F.card:ℝ)≤4*(b:ℝ)^2) :
    2*(F.card:ℝ)*(2*((L n)^6/n)) ≤ powN n (-99/100) := by
  have hn1:= L77_m120 hn
  have hn0: 0 < (n:ℝ):= by linarith
  have hl:= (L77_m122 hn).1
  have hb:= L77_m134 hn h
  have h₀: 4*(F.card:ℝ)≤144*(L n)^2 := by
    linarith only [hf, pow_le_pow_left₀ (Nat.cast_nonneg (α:= ℝ) b) hb 2]
  have h₁: 4*(F.card:ℝ)*(L n)^6≤(1000*L n)^8 := by
    refine (mul_le_mul_of_nonneg_right h₀ (by positivity: 0≤(L n)^6)).trans ?_
    rw [mul_pow]
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h₄:= h₁.trans ((L77_m126 hn).trans
    (L77_m131 hn (by norm_num: (0.001:ℝ)≤1/100)))
  rw [show 2*(F.card:ℝ)*(2*((L n)^6/n)) =
      4*(F.card:ℝ)*(L n)^6/n by ring]
  apply (div_le_iff₀ hn0).mpr
  have he: powN n (1/100) = powN n (-99/100)*n := by
    unfold powN
    rw [show (1:ℝ)/100 = -99/100+1 by norm_num, rpow_add hn0, rpow_one]
  exact h₄.trans he.le
lemma L77_m136
    (p:Block n → ℝ) (F:Fam n) (hf: (F.card:ℝ)≤4*(b:ℝ)^2)
    (hp: ∀ a∈F, |p a-1/2|≤(L n)^6/n) :
    |allOn p F-fair F| ≤ powN n (-99/100)*fair F := by
  have hn1:= L77_m120 hn
  have hsm: powN n (-99/100) < 1 :=
    rpow_lt_one_of_one_lt_of_neg hn1 (by norm_num)
  have hsm': 0 < powN n (-99/100) :=
    rpow_pos_of_pos (L77_m119 hn).1 _
  by_cases hne:F.Nonempty
  · let x:ℝ:= 2*((L n)^6/n)
    have hx: 0 ≤ x:= by unfold x; positivity
    have hcard: 1≤(F.card:ℝ) := by
      exact_mod_cast (show 1≤F.card from card_pos.mpr hne)
    have hle: 2*(F.card:ℝ)*x ≤ powN n (-99/100):= L77_m135 hn h F hf
    have hx1: x≤1/2:= by linarith only [hle,hsm,mul_le_mul_of_nonneg_right hcard hx]
    have hm: (F.card:ℝ)*x≤1/2:= by linarith
    refine (L77_m16 p F hx hx1 hm ?_).trans
      (mul_le_mul_of_nonneg_right hle (by unfold fair pwr; positivity))
    intro a ha
    dsimp [x]
    linarith [hp a ha]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simpa [allOn,fair,pwr] using hsm'.le
lemma L77_m137
    (p:Block n → ℝ) (F:Fam n) (hf: (F.card:ℝ)≤4*(b:ℝ)^2)
    (hp: ∀ a∈F, |p a-1/2|≤(L n)^6/n) : allOn p F≤2*fair F := by
  have he:= (abs_le.mp (L77_m136 hn h p F hf hp)).2
  have hlt: powN n (-99/100) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (L77_m120 hn) (by norm_num)
  have hpos: 0 ≤ fair F:= by unfold fair pwr; positivity
  linarith [mul_le_mul_of_nonneg_right hlt.le hpos]
lemma L77_m138
    (p:Block n → ℝ) (F:Fam n) (hf: (F.card:ℝ)≤4*(b:ℝ)^2)
    (h2: 2≤F.card)
    (hp: ∀ a∈F, |p a-1/2|≤(L n)^6/n) : allOn p F≤1/2 := by
  have hpow: 4≤(2:ℝ)^F.card := by
    have ht:= pow_le_pow_right₀ (one_le_two: (1:ℝ)≤2) h2
    norm_num at ht
    exact ht
  have hfair: fair F≤1/4 := by
    apply (div_le_iff₀ (show 0 < pwr F.card by unfold pwr; positivity)).mpr
    unfold pwr
    linarith
  linarith [L77_m137 hn h p F hf hp]
lemma L77_m139 (P:Fam n) (hp: admB b H P)
    (p:Block n → ℝ) (hp': ∀ a, |p a-1/2|≤(L n)^6/n) :
    let q:= L77_m96 p
    let W:= inside P \ inside H
    (∑ U∈exceptional b H with ¬ Disjoint (free H U) W, allOn q (free H U \ W)) ≤
      2*powN n (-1/10) := by
  intro q W
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp.2.2.1 (show (0:ℝ)≤2 by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro U hU
  have ht:U∈tests b H:= (mem_filter.mp (mem_filter.mp hU).1).1
  obtain ⟨hsub,hcard⟩:= L77_m20 b H ht W
  apply L77_m137 hn h q _ hcard
  intro a ha
  dsimp [q,L77_m96]
  rw [if_pos (hsub ha)]
  exact hp' a
lemma L77_m140: 6 ≤ b := by
  have hbig:= L77_m121 hn
  have hle:= log_le_sub_one_of_pos (L77_m119 hn).1
  have h': 2*(n:ℝ)/pwr (b-1) < 1 :=
    (L77_m133 hn h).trans_lt
      (rpow_lt_one_of_one_lt_of_neg (L77_m120 hn) (by norm_num))
  have hb:= (div_lt_iff₀ (show 0 < pwr (b-1) by unfold pwr; positivity)).mp h'
  by_contra! hsmall
  have hpow: pwr (b-1)≤2^4 :=
    pow_le_pow_right₀ (one_le_two: (1:ℝ)≤2) (by omega)
  linarith only [hpow,hb,hbig,hle]
lemma L77_m141 (P:Fam n) (hp: admB b H P)
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n)
    (D:Finset (Block n × Fin n)) (hd:D⊆stars (b-1) H P) :
    let q:= L77_m96 p
    (∑ uv∈D, ∑ U∈exceptional b H with ¬ Disjoint (free H U) (star uv.1 uv.2),
      allOn q (free H U∪star uv.1 uv.2))≤2*powN n (-1/10) := by
  intro q
  let f:= fun uv:Block n × Fin n =>
    ∑ U∈exceptional b H with ¬ Disjoint (free H U) (star uv.1 uv.2),
      fair (free H U∪star uv.1 uv.2)
  have hf: (∑ uv∈D, f uv) ≤ powN n (-1/10) := by
    refine (sum_le_sum_of_subset_of_nonneg hd ?_).trans hp.2.2.2
    intro uv _ _
    apply sum_nonneg
    intro U _
    unfold fair pwr
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (zero_le_two: (0:ℝ)≤2))
  rw [mul_sum]
  apply sum_le_sum
  intro uv huv
  obtain ⟨_,hc,hx,_⟩:= mem_filter.mp (hd huv)
  obtain ⟨hs,hst⟩:= L77_m38 uv.1 uv.2 hx
  unfold f
  rw [mul_sum]
  apply sum_le_sum
  intro U hu
  have ht:U∈tests b H:= (mem_filter.mp (mem_filter.mp hu).1).1
  have hcard:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
  have hf': (free H U).card ≤ b^2 := by
    have hle: (free H U).card≤(pairs U).card:= card_le_card sdiff_subset
    rw [pairs, card_powersetCard, hcard] at hle
    exact hle.trans (Nat.choose_le_pow b 2)
  have hb: (star uv.1 uv.2).card ≤ b^2 := by
    rw [hs,hc]
    have hsq: b ≤ b^2 := by
      have hlarge:= L77_m140 hn h
      nlinarith only [hlarge]
    omega
  have hle: (free H U∪star uv.1 uv.2).card≤4*b^2 :=
    (card_union_le _ _).trans (by omega)
  apply L77_m137 hn h q _ (by exact_mod_cast hle)
  intro e he
  have he2: e.card = 2 := by
    rcases mem_union.mp he with he | he
    · exact (mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
    · exact (hst e he).2.2
  have he': e∈pairs (univ:Block n) :=
    mem_powersetCard.mpr ⟨Finset.subset_univ _,he2⟩
  unfold q L77_m96
  rw [if_pos he']
  exact hp' e
lemma L77_m142
    (P:Fam n) (T:Finset (Block n × Fin n)) (ht:T⊆stars (b-1) H P)
    (p:Block n → ℝ) (hp: ∀ e, |p e-1/2|≤(L n)^6/n) :
    let q:= L77_m96 p
    |(∑ uv∈T, allOn q (star uv.1 uv.2))-(T.card:ℝ)/pwr (b-1)| ≤
      T.card*(powN n (-99/100)/pwr (b-1)) := by
  intro q
  have hx (uv) (hu: uv∈T) :
      |allOn q (star uv.1 uv.2)-1/pwr (b-1)| ≤ powN n (-99/100)/pwr (b-1) := by
    obtain ⟨_,hc,hv,_⟩:= mem_filter.mp (ht hu)
    obtain ⟨hcard,hst⟩:= L77_m38 uv.1 uv.2 hv
    rw [hc] at hcard
    have hb:= L77_m140 hn h
    have hs: ((star uv.1 uv.2).card:ℝ)≤4*(b:ℝ)^2 := by
      exact_mod_cast (show (star uv.1 uv.2).card≤4*b^2 by
        rw [hcard]
        have hsq: b ≤ b^2:= by nlinarith only [hb]
        omega)
    have hp': ∀ a∈star uv.1 uv.2, |q a-1/2|≤(L n)^6/n := by
      intro a ha
      have he: a∈pairs (univ:Block n) :=
        mem_powersetCard.mpr ⟨Finset.subset_univ _,(hst a ha).2.2⟩
      unfold q L77_m96
      rw [if_pos he]
      exact hp _
    have h':= L77_m136 hn h q _ hs hp'
    rw [fair,hcard,← mul_div_assoc,mul_one] at h'
    exact h'
  have heq: (T.card:ℝ)/pwr (b-1) = ∑ _uv∈T, 1/pwr (b-1) := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rw [heq,← sum_sub_distrib,← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ hx)
lemma L77_m143 :
    2*(n:ℝ)/pwr (b-1) ≤ powN n (-9/10) :=
  (L77_m133 hn h).trans (rpow_le_rpow_of_exponent_le
    (L77_m120 hn).le (by norm_num))
lemma L77_m144 (P:Fam n) (hp:Legal b H M K r P)
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n)
    (U:Block n) (hu:U∈ordinary b H)
    (hpart: ∃ V∈P, V.card = b-1 ∧ V⊆U) :
    let q:= L77_m96 p
    allOn q (free H U \ (inside P \ inside H))≤4/pwr (b-1) := by
  intro q
  let T:= free H U \ (inside P \ inside H)
  have hb:= L77_m140 hn h
  have ht: b-1≤T.card+1:= L77_m115 (by omega) P hp U hu hpart
  have hpow: pwr (b-1) ≤ pwr T.card*2 := by
    unfold pwr
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) ht
  obtain ⟨he,hc⟩:= L77_m20 b H (Finset.mem_sdiff.mp hu).1 (inside P \ inside H)
  have hp0: ∀ e∈T, |q e-1/2|≤(L n)^6/n := by
    intro e hem
    unfold q L77_m96
    rw [if_pos (he hem)]
    exact hp' e
  refine (L77_m137 hn h q T hc hp0).trans ?_
  unfold fair
  rw [← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by unfold pwr; positivity) (by unfold pwr; positivity)).mpr
  linarith only [hpow]
lemma L77_m145 (P:Fam n) (hp:Legal b H M K r P)
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n)
    (X S:Fam n) (hs:S⊆ordinary b H \ X)
    (hs': ∀ U∈S, ∃ V∈P, V.card = b-1 ∧ V⊆U) :
    let c:= b-1
    let q:= L77_m96 p
    let R:= ((P.filter fun V => V.card = c) ×ˢ (univ:Block n)).image
      fun uv => insert uv.2 uv.1
    X⊆R → (r c:ℝ)*n/pwr c≤X.card/pwr c+3*powN n (-44/100) →
    (∑ U∈S, allOn q (free H U \ (inside P \ inside H)))≤12*powN n (-44/100) := by
  intro c q R hx hcount
  have hb:= L77_m140 hn h
  have hr: (P.filter fun V => V.card = c).card = r c := by
    exact (L77_m108 hp).2.2.2 c (mem_Icc.mpr ⟨by unfold c; omega,le_rfl⟩)
  have hR:R.card ≤ r c*n := by
    unfold R
    refine card_image_le.trans ?_
    rw [card_product,hr,card_univ,Fintype.card_fin]
  have hsub:S⊆R \ X := by
    intro U hu
    obtain ⟨ho,hx'⟩:= Finset.mem_sdiff.mp (hs hu)
    exact Finset.mem_sdiff.mpr ⟨(L77_m54 (by omega) P U ho).mp (hs' U hu),hx'⟩
  have hN:S.card+X.card ≤ r c*n := by
    have hle:= card_le_card hsub
    have he:= card_sdiff_add_card_eq_card hx
    omega
  have hN': (S.card:ℝ)+X.card≤(r c:ℝ)*n:= by exact_mod_cast hN
  have hdiv:= (div_le_div_of_nonneg_right hN' (show 0 ≤ pwr c by unfold pwr; positivity)).trans hcount
  rw [add_div] at hdiv
  calc
    _≤∑ _U∈S, (4:ℝ)/pwr c :=
      sum_le_sum fun U hu => L77_m144 hn h P hp p hp' U
        (Finset.mem_sdiff.mp (hs hu)).1 (hs' U hu)
    _ = 4*((S.card:ℝ)/pwr c):= by rw [sum_const,nsmul_eq_mul]; ring
    _≤_:= by linarith only [hdiv]
lemma L77_m146 (P:Fam n) (hp:Legal b H M K r P)
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n)
    (V:Block n) (hv:V∈P) (U:Block n) (hu:U∈ordinary b H) :
    let t:= (U∩V).card
    let q:= L77_m96 p
    allOn q (free H U \ (inside P \ inside H))≤4/pwr (t*(b-t)) := by
  intro t q
  let T:= free H U \ (inside P \ inside H)
  have ht: t*(b-t)≤T.card+1:= L77_m116 P hp V hv U hu
  have hpow: pwr (t*(b-t)) ≤ pwr T.card*2 := by
    unfold pwr
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) ht
  obtain ⟨he,hc⟩:= L77_m20 b H (Finset.mem_sdiff.mp hu).1 (inside P \ inside H)
  have hp0: ∀ e∈T, |q e-1/2|≤(L n)^6/n := by
    intro e hem
    unfold q L77_m96
    rw [if_pos (he hem)]
    exact hp' e
  refine (L77_m137 hn h q T hc hp0).trans ?_
  unfold fair
  rw [← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by unfold pwr; positivity) (by unfold pwr; positivity)).mpr
  linarith only [hpow]
lemma L77_m147 :
    6 ≤ n ∧ (b:ℝ)^2 ≤ powN n 0.001 ∧ (b:ℝ) ≤ powN n 0.001 ∧
      d b ≤ powN n 0.001 ∧ 100000 ≤ powN n 0.001 := by
  have hx:= (L77_m122 hn).1
  have hb:= L77_m134 hn h
  have hu: (1000*L n)^2 ≤ powN n 0.001 :=
    (pow_le_pow_right₀ (by linarith only [hx] : 1≤1000*L n)
      (by norm_num: 2≤8)).trans (L77_m126 hn)
  have hl: (b:ℝ)^2 ≤ powN n 0.001 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hb,hx] : (b:ℝ)≤1000*L n) 2).trans hu
  have h6: (6:ℝ) ≤ b:= by exact_mod_cast L77_m140 hn h
  have hN: 6 ≤ n := by
    have hp:= log_le_sub_one_of_pos (L77_m119 hn).1
    have: (6:ℝ) ≤ n:= by linarith only [hp,L77_m121 hn]
    exact_mod_cast this
  have hD: d b≤(b:ℝ)^2:= by unfold d; exact_mod_cast Nat.choose_le_pow b 2
  exact ⟨hN,hl,by nlinarith only [hl,h6],hD.trans hl, by nlinarith only [hu,hx]⟩
lemma L77_m148 :
    (n:ℝ)*((b:ℝ)*powN n (-113/100)) ≤ powN n (-1/10) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (L77_m147 hn h).2.2.1 (L77_m61 _ _)) (Nat.cast_nonneg _)).trans ?_
  rw [show (n:ℝ) = powN n 1 by simp [powN],L77_m132 hn,L77_m132 hn]
  exact L77_m131 hn (by norm_num)
lemma L77_m149
    {x a c:ℝ} (hx: x≤100000) (hac: 0.001+a ≤ c) :
    x*powN n a ≤ powN n c := by
  refine (mul_le_mul_of_nonneg_right (hx.trans (L77_m147 hn h).2.2.2.2)
    (L77_m61 _ _)).trans ?_
  rw [L77_m132 hn]
  exact L77_m131 hn hac
lemma L77_m150 :
    let D:= powN n (max 0 y+1/10000)
    ((b-1:ℕ):ℝ)*(1+2*(D+2*b)) ≤ powN n (55/100) := by
  intro D
  have hb:= (L77_m147 hn h).2.2.1
  have hc:= (Nat.cast_le (α:= ℝ) |>.mpr (Nat.sub_le b 1)).trans hb
  let v:= powN n (52/100)
  have hv: 1 ≤ v:= one_le_rpow (L77_m120 hn).le (by norm_num)
  have hD:D ≤ v:= L77_m131 hn (by
    have hm: max 0 y≤51/100:= max_le (by norm_num) h.2.2.2
    linarith only [hm])
  have hx: 1+2*(D+2*b)≤7*v := by
    have h': (b:ℝ) ≤ v:= hb.trans (L77_m131 hn (by norm_num))
    linarith only [hv,hD,h']
  refine (mul_le_mul hc hx (by unfold D powN; positivity) (L77_m61 _ _)).trans ?_
  rw [mul_left_comm, L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m151 (J:ℝ) :
    let c:= b-1
    let D:= powN n (max 0 y+1/10000)
    (n:ℝ)*n*(powN n (-99/100)/pwr c) +
      ((powN n (55/100)+J)*n+n*(c:ℝ)*(1+2*(D+2*b)))/pwr c ≤
      3*powN n (-44/100)+J*((n:ℝ)/pwr c) := by
  intro c D
  have hn0:= (L77_m119 hn).1
  have hn1:= (L77_m120 hn).le
  have hden: 0 < pwr c:= by unfold pwr; positivity
  have h₀: (n:ℝ)*powN n (-99/100) ≤ powN n (55/100) := by
    calc
      _ = (n:ℝ)^((1:ℝ)+(-99/100)):= by rw [rpow_add hn0,rpow_one]; rfl
      _≤_:= rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h₁: (c:ℝ)*(1+2*(D+2*b)) ≤ powN n (55/100):= L77_m150 hn h
  have h₂: (n:ℝ)/pwr c ≤ powN n (-99/100) := by
    have hl: 2*(n:ℝ)/pwr c ≤ powN n (-99/100):= L77_m133 hn h
    exact (div_le_div_of_nonneg_right (by linarith only [hn0]) hden.le).trans hl
  have h₃: powN n (55/100)*powN n (-99/100) = powN n (-44/100) := by
    unfold powN
    rw [← rpow_add hn0]
    norm_num
  have hp: 0 ≤ powN n (55/100):= rpow_nonneg hn0.le _
  have hm: (n:ℝ)/pwr c*powN n (55/100) ≤ powN n (-44/100) := by
    rw [← h₃,mul_comm ((n:ℝ)/pwr c)]
    exact mul_le_mul_of_nonneg_left h₂ hp
  have hmul:= mul_le_mul_of_nonneg_left h₀ (div_nonneg hn0.le hden.le)
  have hmul':= mul_le_mul_of_nonneg_left h₁ (div_nonneg hn0.le hden.le)
  calc
    _ = ((n:ℝ)/pwr c)*((n:ℝ)*powN n (-99/100)) +
        ((n:ℝ)/pwr c)*powN n (55/100) +
        ((n:ℝ)/pwr c)*((c:ℝ)*(1+2*(D+2*b)))+J*((n:ℝ)/pwr c):= by ring
    _≤_:= by linarith only [hm,hmul,hmul']
lemma L77_m152 (hr:RegularB b y H)
    (P Q W:Fam n) (hp:Legal b H M K r P)
    (hW: ∀ e∈W, e.card = 2) (hw: ∀ x:Fin n, num W (fun e => x∈e)≤2*(b:ℝ))
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n) :
    let c:= b-1
    let q:= L77_m96 p
    ∃ T⊆stars c H P,
      (∀ uv∈T, Disjoint (star uv.1 uv.2) W) ∧
      (∀ uv∈T, ∀ A∈Q, 4*(uv.1∩A).card≤3*c) ∧
      ((r c:ℝ)*n/pwr c≤T.card/pwr c +
        (3*powN n (-44/100)+bigJ c P Q*((n:ℝ)/pwr c))) ∧
      |(∑ uv∈T, allOn q (star uv.1 uv.2))-(r c:ℝ)*n/pwr c| ≤
        3*powN n (-44/100)+bigJ c P Q*((n:ℝ)/pwr c) := by
  intro c q
  let A:= P.filter fun U => U.card = c ∧ Disjoint (pairs U) (inside H) ∧
      ∀ V∈Q, 4*(U∩V).card≤3*c
  let ok:= fun (U:Block n) (x:Fin n) => x∉U ∧ Disjoint (star U x) (inside H) ∧
    Disjoint (star U x) W
  let T:= (A ×ˢ (univ:Block n)).filter fun uv => ok uv.1 uv.2
  have hb:= L77_m140 hn h
  obtain ⟨hT,hd,ht,hr',hc⟩:= L77_m113 (by omega: 3 ≤ b) hr P Q W hp hW hw
  have hden: 0 < pwr c:= by unfold pwr; positivity
  refine ⟨T,hT,hd,?_,?_,?_⟩
  · intro uv huv
    have ha: uv.1∈A:= (mem_product.mp (mem_filter.mp huv).1).1
    exact (mem_filter.mp ha).2.2.2
  · have hpos: 0 ≤ powN n (-99/100):= rpow_nonneg (Nat.cast_nonneg _) _
    have hnn: 0≤(n:ℝ)*n*(powN n (-99/100)/pwr c):= by positivity
    have hle:= div_le_div_of_nonneg_right hc hden.le
    rw [add_div] at hle
    exact hle.trans (add_le_add le_rfl ((le_add_of_nonneg_left hnn).trans
      (L77_m151 hn h (bigJ c P Q))))
  · refine le_trans ?_ (L77_m151 hn h _)
    have hpow: 0 ≤ powN n (-99/100):= rpow_nonneg (Nat.cast_nonneg _) _
    have hupper: (T.card:ℝ)≤(r c:ℝ)*n:= by exact_mod_cast ht
    have hupper': (T.card:ℝ)≤(n:ℝ)*n :=
      hupper.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr') (Nat.cast_nonneg _))
    refine (abs_sub_le _ ((T.card:ℝ)/pwr c) _).trans (add_le_add ?_ ?_)
    · exact (L77_m142 hn h P T hT p hp').trans
        (mul_le_mul_of_nonneg_right hupper' (div_nonneg hpow hden.le))
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (div_le_div_of_nonneg_right hupper hden.le)), ← sub_div]
      apply div_le_div_of_nonneg_right _ hden.le
      exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact hc)
lemma L77_m153 (hr:RegularB b y H)
    (P:Fam n) (hp:Legal b H M K r P)
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n) :
    let W:= inside P \ inside H
    let c:= b-1
    let q:= L77_m96 p
    let I:= L77_m97 b H W
    let j:= fun T:Fam n =>
      ∑ E∈exceptional b H with ¬ Disjoint (free H E) T, allOn q (free H E∪T)
    ∃ X:Fam n, (I∪X)⊆ordinary b H ∧ (∀ U∈I∪X, 2≤(free H U \ W).card) ∧
      |(∑ U∈X, allOn q (free H U \ W))-(r c:ℝ)*n/pwr c| ≤
        3*powN n (-44/100) ∧
      (∑ U∈X, j (free H U \ W))≤2*powN n (-1/10) ∧
      X⊆(((P.filter fun V => V.card = c) ×ˢ (univ:Block n)).image
        fun uv => insert uv.2 uv.1) ∧
      (r c:ℝ)*n/pwr c≤X.card/pwr c+3*powN n (-44/100) ∧
      (∀ U∈X, ∃ uv:Block n × Fin n, U = insert uv.2 uv.1 ∧
        Disjoint (star uv.1 uv.2) W ∧
        ((uv∈stars c H P ∧ ∀ V∈(∅ : Fam n), 4*(uv.1∩V).card≤3*c) ∨
         (uv∈stars c H (∅ : Fam n) ∧ ∀ V∈P, 4*(uv.1∩V).card≤3*c))) := by
  intro W c q I j
  have hb:= L77_m140 hn h
  have hw:= L77_m114 P ∅ hp (Or.inl rfl)
  have he: (inside P \ inside H)∪(inside (∅ : Fam n) \ inside H) = W := by
    simp [inside,W]
  dsimp only at hw
  rw [he] at hw
  obtain ⟨T,ht,hd,_,hcount,hm⟩:= L77_m152 hn h hr P ∅ W hp hw.1 hw.2 p hp'
  have h0: bigJ c P (∅ : Fam n) = 0:= by simp [bigJ,num]
  have hm': |(∑ uv∈T, allOn q (star uv.1 uv.2))-(r c:ℝ)*n/pwr c| ≤
      3*powN n (-44/100) := by
    change |(∑ uv∈T, allOn q (star uv.1 uv.2))-(r c:ℝ)*n/pwr c| ≤
      3*powN n (-44/100)+bigJ c P ∅ * ((n:ℝ)/pwr c) at hm
    rwa [h0,zero_mul,add_zero] at hm
  have hd': ∀ uv∈T, (∃ R:Fam n, inside R \ inside H⊆W ∧
      uv∈stars (b-1) H R) ∧ Disjoint (star uv.1 uv.2) W :=
    fun uv hu => ⟨⟨P,fun _ h' => h',ht hu⟩,hd uv hu⟩
  have hsep: ∀ uv∈T, ∀ wz∈T, uv.1≠wz.1 → 4*(uv.1∩wz.1).card≤3*(b-1) := by
    have hp': disj P:= (L77_m108 hp).1
    have hmem (uv) (hu: uv∈T) : uv.1∈P :=
      (mem_product.mp (mem_filter.mp (ht hu)).1).1
    intro uv hu wz hw' hne
    have hdis:Disjoint uv.1 wz.1:= hp' (hmem _ hu) (hmem _ hw') hne
    simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]
  obtain ⟨h₁,h₂,hiX,h₄,h₅⟩:= L77_m99 hb W T hd' hsep q
  refine ⟨_,h₁,h₂,?_,?_,?_,?_,?_⟩
  · rw [h₄]
    exact hm'
  · apply h₅.trans_le
    exact L77_m141 hn h P hp.1 p hp' T ht
  · intro U hu
    obtain ⟨uv,hm,rfl⟩:= mem_image.mp hu
    obtain ⟨hx,hc,_⟩:= mem_filter.mp (ht hm)
    exact mem_image.mpr ⟨uv,mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hx).1,hc⟩,mem_univ _⟩,rfl⟩
  · rw [hiX]
    change (r c:ℝ)*n/pwr c≤T.card/pwr c +
      (3*powN n (-44/100)+bigJ c P ∅ * ((n:ℝ)/pwr c)) at hcount
    rwa [h0,zero_mul,add_zero] at hcount
  · intro U hu
    obtain ⟨uv,hv,rfl⟩:= mem_image.mp hu
    exact ⟨uv,rfl,hd uv hv,Or.inl ⟨ht hv,by simp⟩⟩
lemma L77_m154 (hr:RegularB b y H)
    (P Q:Fam n) (hp:Legal b H M K r P) (hq:Legal b H M K r Q)
    (p:Block n → ℝ) (hp': ∀ e, |p e-1/2|≤(L n)^6/n) :
    let W:= (inside P \ inside H)∪(inside Q \ inside H)
    let c:= b-1
    let q:= L77_m96 p
    let I:= L77_m97 b H W
    let j:= fun T:Fam n =>
      ∑ E∈exceptional b H with ¬ Disjoint (free H E) T, allOn q (free H E∪T)
    ∃ X:Fam n, (I∪X)⊆ordinary b H ∧ (∀ U∈I∪X, 2≤(free H U \ W).card) ∧
      |(∑ U∈X, allOn q (free H U \ W))-2*((r c:ℝ)*n/pwr c)| ≤
        6*powN n (-44/100)+bigJ c P Q*powN n (-9/10) ∧
      (∑ U∈X, j (free H U \ W))≤4*powN n (-1/10) ∧
      (∀ U∈X, ∃ uv:Block n × Fin n, U = insert uv.2 uv.1 ∧
        Disjoint (star uv.1 uv.2) W ∧
        ((uv∈stars c H P ∧ ∀ V∈Q, 4*(uv.1∩V).card≤3*c) ∨
         (uv∈stars c H Q ∧ ∀ V∈P, 4*(uv.1∩V).card≤3*c))) := by
  intro W c q I j
  have hb:= L77_m140 hn h
  obtain ⟨hw,hw'⟩:= L77_m114 P Q hp (Or.inr hq)
  obtain ⟨T,ht,hd,ho,_,hm⟩:= L77_m152 hn h hr P Q W hp hw hw' p hp'
  obtain ⟨V,hv,hd',ho',_,hm'⟩:= L77_m152 hn h hr Q P W hq hw hw' p hp'
  have hdis (A:Fam n) (ha:Legal b H M K r A) : disj A:= (L77_m108 ha).1
  have hmem (uv) (hu: uv∈T) : uv.1∈P ∧ uv.1.card = c ∧
      ∀ A∈Q, 4*(uv.1∩A).card≤3*c := by
    obtain ⟨hx,hc,_⟩:= mem_filter.mp (ht hu)
    exact ⟨(mem_product.mp hx).1,hc,ho uv hu⟩
  have hmem' (uv) (hu: uv∈V) : uv.1∈Q :=
    (mem_product.mp (mem_filter.mp (hv hu)).1).1
  obtain ⟨htv,hsep⟩:= L77_m46 (by unfold c; omega: 0 < c)
    P Q (hdis _ hp) (hdis _ hq) T V hmem hmem'
  have hboth: ∀ uv∈T∪V, (∃ R:Fam n, inside R \ inside H⊆W ∧
      uv∈stars (b-1) H R) ∧ Disjoint (star uv.1 uv.2) W := by
    intro uv hu
    rcases mem_union.mp hu with hu | hu
    · exact ⟨⟨P,Finset.subset_union_left,ht hu⟩,hd uv hu⟩
    · exact ⟨⟨Q,Finset.subset_union_right,hv hu⟩,hd' uv hu⟩
  obtain ⟨h₁,h₂,_,h₄,h₅⟩:= L77_m99 hb W (T∪V) hboth hsep q
  refine ⟨_,h₁,h₂,?_,?_,?_⟩
  · rw [h₄,sum_union htv]
    let z:= (r c:ℝ)*n/pwr c
    let v:= fun uv:Block n × Fin n => allOn q (star uv.1 uv.2)
    let a:= powN n (-44/100)
    let j0:= bigJ c P Q
    change |(∑ uv∈T, v uv)+(∑ uv∈V, v uv)-2*z| ≤
      6*a+j0*powN n (-9/10)
    change |(∑ uv∈T, v uv)-z|≤3*a+j0*((n:ℝ)/pwr c) at hm
    change |(∑ uv∈V, v uv)-z|≤3*a+bigJ c Q P*((n:ℝ)/pwr c) at hm'
    rw [L77_m53 c Q P] at hm'
    have hj: 0 ≤ j0:= by unfold j0 bigJ num; positivity
    have hle: 2*((n:ℝ)/pwr c) ≤ powN n (-9/10) := by
      rw [← mul_div_assoc]
      exact L77_m143 hn h
    have hmul:= mul_le_mul_of_nonneg_left hle hj
    have ha: 3*a+j0*((n:ℝ)/pwr c)+(3*a+j0*((n:ℝ)/pwr c)) ≤
        6*a+j0*powN n (-9/10):= by linarith only [hmul]
    rw [show (∑ uv∈T, v uv)+(∑ uv∈V, v uv)-2*z =
        ((∑ uv∈T, v uv)-z)+((∑ uv∈V, v uv)-z) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hm hm').trans ha)
  · apply h₅.trans_le
    rw [sum_union htv]
    refine (add_le_add (L77_m141 hn h P hp.1 p hp' T ht)
      (L77_m141 hn h Q hq.1 p hp' V hv)).trans ?_
    exact le_of_eq (by ring)
  · intro U hu
    obtain ⟨uv,hm,rfl⟩:= mem_image.mp hu
    rcases mem_union.mp hm with hm | hm
    · exact ⟨uv,rfl,hd uv hm,Or.inl ⟨ht hm,ho uv hm⟩⟩
    · exact ⟨uv,rfl,hd' uv hm,Or.inr ⟨hv hm,ho' uv hm⟩⟩
lemma L77_m155 :
    16*nu n b ≤ powN n (-1/10)*(powN n (9/10))^2 := by
  rw [h.2.1,pow_two,L77_m132 hn,L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by linarith only [h.2.2.2])
lemma L77_m156 :
    0 ≤ theta n b ∧ theta n b ≤ powN n (-0.48) := by
  have hn0:= (L77_m119 hn).1
  have h6: (6:ℝ) ≤ n:= by exact_mod_cast (L77_m147 hn h).1
  have hd: (n:ℝ)^2≤4*d n := by
    have h2: 2*d n = (n:ℝ)*(n-1:ℝ) := by
      have ht:= Nat.choose_mul (n:= n) (k:= 2) (s:= 1) (by norm_num)
      norm_num at ht
      unfold d
      rw [← Nat.cast_one (R:= ℝ), ← Nat.cast_sub (by have:= (L77_m147 hn h).1; omega)]
      exact_mod_cast (by linarith only [ht] : 2*n.choose 2 = n*(n-1))
    nlinarith only [h6,h2]
  have hd0: 0 < d n:= by nlinarith only [hd,hn0]
  unfold theta
  rw [h.2.1]
  refine ⟨div_nonneg (mul_nonneg (L77_m61 _ _) (by unfold d; positivity)) hd0.le, ?_⟩
  apply (div_le_iff₀ hd0).mpr
  apply le_of_mul_le_mul_left _ (by norm_num: (0:ℝ) < 4)
  calc
    _≤4*(powN n (1+y)*powN n 0.001) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (L77_m147 hn h).2.2.2.1 (L77_m61 _ _)) (by norm_num)
    _ ≤ powN n (-0.48)*powN n 2 := by
      rw [L77_m132 hn, L77_m132 hn]
      exact L77_m149 hn h (by norm_num) (by linarith only [h.2.2.2])
    _≤_ := by
      have he: powN n 2 = (n:ℝ)^2:= by norm_num [powN]
      rw [he, mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left hd (L77_m61 _ _)
lemma L77_m157 {D z:ℝ}
    (hd:D ≤ powN n z) (hd0: 0≤D) :
    let t:= 2*(b:ℝ)/n
    theta n b*(2*D*t+n*D*t^2) ≤ powN n (z-1.47) := by
  intro t
  have hn0:= (L77_m119 hn).1
  have he: 2*D*t+n*D*t^2 = 4*D*((b:ℝ)+b^2)*powN n (-1) := by
    unfold t powN
    rw [rpow_neg_one]
    field_simp
    ring
  obtain ⟨_,hb,hb',_⟩:= L77_m147 hn h
  rw [he]
  calc
    _ ≤ powN n (-0.48)*(4*powN n z*(powN n 0.001+powN n 0.001)*powN n (-1)) := by
      have hθ:= (L77_m156 hn h).2
      unfold powN at *
      gcongr
    _ = 8*(powN n (-0.48)*powN n z*powN n 0.001*powN n (-1)):= by ring
    _≤_ := by
      rw [L77_m132 hn,L77_m132 hn,L77_m132 hn]
      exact L77_m149 hn h (by norm_num) (by linarith)
lemma L77_m158 (P Q:Fam n)
    (hp:Legal b H M K r P) (hq:Q = ∅ ∨ Legal b H M K r Q) :
    let W:= (inside P \ inside H)∪(inside Q \ inside H)
    (∀ e∈W, e.card = 2 ∧ e∉inside H) ∧
      (∀ x, num W (fun e => x∈e)≤2*(b:ℝ)) ∧ (W.card:ℝ) ≤ powN n 1.01 := by
  intro W
  obtain ⟨ht,hd⟩:= L77_m114 P Q hp hq
  have hc:W.card ≤ b*n := by
    rcases hq with rfl|hq
    · have h':= (L77_m109 P hp).1
      simpa [W,inside] using (show (inside P \ inside H).card ≤ b*n by omega)
    · exact (L77_m110 P Q hp hq).1
  refine ⟨fun e he => ⟨ht e he,(mem_union.mp he).elim
    (fun h' => (Finset.mem_sdiff.mp h').2) (fun h' => (Finset.mem_sdiff.mp h').2)⟩,hd,?_⟩
  have h': (W.card:ℝ)≤(b:ℝ)*n:= by exact_mod_cast hc
  refine h'.trans ((mul_le_mul_of_nonneg_right (L77_m147 hn h).2.2.1
    (Nat.cast_nonneg n)).trans ?_)
  have he: (n:ℝ) = powN n 1:= by simp [powN]
  conv_lhs => rhs; rw [he]
  rw [L77_m132 hn]
  exact L77_m131 hn (by norm_num)
lemma L77_m159
    (T W:Fam n) (ht: (T.card:ℝ) ≤ d b) (f:Block n → ℝ)
    (hf: ∀ e∈T, |f e-(if e∈W then (1:ℝ)/2 else 1)*theta n b| ≤ powN n (-0.94)) :
    |(∑ e∈T, f e)-((T.card:ℝ)-(T∩W).card/2)*theta n b| ≤ powN n (-0.93) := by
  have he: ((T.card:ℝ)-(T∩W).card/2) = ∑ e∈T, (if e∈W then (1:ℝ)/2 else 1) := by
    have he' (e:Block n) : (if e∈W then (1:ℝ)/2 else 1) = 1 -
        (if e∈W then (1:ℝ)/2 else 0):= by split <;> norm_num
    simp_rw [he']
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  rw [he,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (ht.trans (L77_m147 hn h).2.2.2.1)
    (L77_m61 _ _)).trans ?_
  rw [L77_m132 hn]
  exact L77_m131 hn (by norm_num)
lemma L77_m160
    {v u g z:ℝ} (hv: 0 ≤ v) (hu: 0 ≤ u)
    (h₁: |u-v| ≤ powN n (-0.99)*v)
    (h₂: |g-z*theta n b| ≤ powN n (-0.93)) (hz: 0 ≤ z) (hz': z ≤ d b) :
    |u*(-1+g)-v*(-1+z*theta n b)| ≤ v*powN n (-0.92) := by
  have hs: powN n (-0.99)≤1 :=
    (rpow_lt_one_of_one_lt_of_neg (L77_m120 hn) (by norm_num)).le
  have hu': u≤2*v := by
    linarith only [(abs_le.mp h₁).2,mul_le_of_le_one_left hv hs]
  have hzθ:= mul_le_mul (hz'.trans (L77_m147 hn h).2.2.2.1)
    (L77_m156 hn h).2 (L77_m156 hn h).1 (L77_m61 _ _)
  rw [L77_m132 hn] at hzθ
  have hle: z*theta n b≤1:= hzθ.trans
    (rpow_lt_one_of_one_lt_of_neg (L77_m120 hn) (by norm_num)).le
  have ha: |-1+z*theta n b|≤1:= abs_le.mpr (by
    constructor <;> linarith only [hle,mul_nonneg hz (L77_m156 hn h).1])
  rw [show u*(-1+g)-v*(-1+z*theta n b) =
    u*(g-z*theta n b)+(u-v)*(-1+z*theta n b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hu]
  have hx:= mul_le_mul hu' h₂ (abs_nonneg _) (by positivity)
  have hy:= (mul_le_of_le_one_right (abs_nonneg (u-v)) ha).trans
    (h₁.trans (mul_le_mul_of_nonneg_right (L77_m131 hn (by norm_num: (-0.99:ℝ)≤-0.93)) hv))
  have hw:= mul_le_mul_of_nonneg_left (L77_m149 hn h (a:=-0.93) (c:=-0.92)
    (x:=3) (by norm_num) (by norm_num)) hv
  linarith only [hx,hy,hw]
lemma L77_m161 :
    2/pwr (b-1) ≤ powN n (-1.99) := by
  have hn0:= (L77_m119 hn).1
  have hx:= L77_m133 hn h
  refine le_of_mul_le_mul_right ?_ hn0
  rw [div_mul_eq_mul_div]
  refine hx.trans ?_
  conv_rhs => rhs; rw [show (n:ℝ) = powN n 1 by simp [powN]]
  rw [L77_m132 hn]
  exact L77_m131 hn (by norm_num)
lemma L77_m162
    (U:Fam n) (u c:Block n → ℝ) (hu: ∀ i∈U, 0 ≤ u i ∧ u i ≤ powN n (-1.99))
    (a z:ℝ) (ha: a+z≤-0.34) (hz: -0.9 ≤ z)
    (hc: ∀ i∈U, c i ≤ powN n z) (hm: (∑ i∈U, u i) ≤ powN n a) :
    let r:= powN n (-45/100)
    (∑ i∈U, (2*(u i)^2+10*u i*(c i+2*r^2))) ≤ powN n (-0.3) := by
  intro r
  have hr: r^2 ≤ powN n z := by
    unfold r
    rw [sq,L77_m132 hn]
    exact L77_m131 hn (by linarith only [hz])
  have hh (i) (hi: i∈U) : 2*(u i)^2+10*u i*(c i+2*r^2)≤32*(u i*powN n z) := by
    have h0:= (hu i hi).1
    have h1:= (hu i hi).2.trans (L77_m131 hn (show (-1.99:ℝ) ≤ z by linarith only [hz]))
    linarith only [mul_le_mul_of_nonneg_left h1 h0,mul_le_mul_of_nonneg_left hr h0,
      mul_le_mul_of_nonneg_left (hc i hi) h0]
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (L77_m61 _ _))
    (by norm_num: (0:ℝ)≤32)).trans ?_
  rw [L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by linarith only [ha])
lemma L77_m163: 0 < (b:ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (L77_m140 hn h))
lemma L77_m164 :
    b ≤ n ∧ log b ≤ log n/10000 ∧
      (b:ℝ)*log 2≤201/100*log n := by
  have hn0:= (L77_m119 hn).1
  have hl0:= L77_m121 hn
  have hb0:= L77_m163 hn h
  have hbl: log b ≤ log n/100000000000 :=
    (log_le_log hb0 (show (b:ℝ)≤1000*L n by
      linarith only [L77_m134 hn h,(L77_m122 hn).1])).trans (L77_m122 hn).2
  refine ⟨Nat.cast_le.mp ((log_le_log_iff hb0 hn0).mp ?_),by linarith only [hbl,hl0],?_⟩
  · linarith only [hbl,hl0]
  · have h2:= log_two_gt_d9
    have h3:= log_two_lt_d9
    have hL:= log_nonneg (L77_m122 hn).1
    have hpos: 0 < log 2:= by linarith only [h2]
    have hg: g n*log 2 = 2*log n-2*log (L n)-2*log 2 := by
      unfold g
      rw [show L n = log n/log 2 from rfl]
      field_simp
    have hmul:= mul_le_mul_of_nonneg_right (abs_le.mp h.1).2 hpos.le
    linarith only [h2,h3,hL,hg,hmul,hl0]
lemma L77_m165 (t:ℕ)
    (ht3: 3≤(t:ℝ)) (ht': 5*t < 4*b) :
    (t:ℝ)*(2*log b-log n)+(t.choose 2:ℝ)*log 2 +
      (t:ℝ)*log 2≤-29/10*log n := by
  have hl0:= L77_m121 hn
  have h3:= log_two_lt_d9
  have hpos:= log_nonneg (one_le_two: (1:ℝ)≤2)
  obtain ⟨_,hbl,hbu⟩:= L77_m164 hn h
  have htc: 5*(t:ℝ)≤4*(b:ℝ):= by exact_mod_cast ht'.le
  have htu:= mul_le_mul_of_nonneg_right htc hpos
  have htc': ((t:ℝ)+2)*log 2≤165/100*log n := by
    linarith only [htu,hbu,h3,hl0]
  have hv:= mul_le_mul_of_nonneg_left htc' (sub_nonneg.mpr ht3)
  have hc: 2*(t.choose 2:ℝ)≤(t:ℝ)*((t:ℝ)-1) := by
    have ht: 3 ≤ t:= by exact_mod_cast ht3
    rw [← Nat.cast_one (R:= ℝ),← Nat.cast_sub (by omega: 1 ≤ t)]
    exact_mod_cast (show 2*t.choose 2 ≤ t*(t-1) by rw [Nat.choose_two_right]; omega)
  have hc':= mul_le_mul_of_nonneg_right hc hpos
  have ht₀:= mul_le_mul_of_nonneg_left hbl (Nat.cast_nonneg (α:= ℝ) t)
  have ht₁:= mul_le_mul_of_nonneg_right ht3 (by linarith only [hl0] : 0 ≤ log n)
  have ht₂:= mul_le_mul_of_nonneg_left
    (show log 2 ≤ log n/10000 by linarith only [h3,hl0])
    (Nat.cast_nonneg (α:= ℝ) t)
  linarith only [hv,hc',ht₀,ht₁,ht₂,hl0,h3]
lemma L77_m166 (t:ℕ)
    (ht: 2 ≤ t) (ht': 5*t < 4*b) :
    let w:= powN n (9/10)
    (b:ℝ)^t*((pwr (t.choose 2)*w^(min 2 (t.choose 2)))*((b:ℝ)/n)^t)
≤1/(2*(n:ℝ)*b) := by
  intro w
  have hn0:= (L77_m119 hn).1
  have hl0:= L77_m121 hn
  have hb:= L77_m140 hn h
  have hb0:= L77_m163 hn h
  obtain ⟨_,hbl,hbu⟩:= L77_m164 hn h
  have h2:= log_two_gt_d9
  have h3:= log_two_lt_d9
  have hpos: 0 ≤ log 2:= by linarith only [h2]
  unfold w powN pwr
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_rpow hn0,log_pow,log_div hb0.ne' hn0.ne',
      log_div (by norm_num) (by positivity),log_one,
      log_mul (by positivity) hb0.ne',log_mul (by norm_num) hn0.ne']
  by_cases ht2: t = 2
  · subst t
    rw [Nat.choose_self,min_eq_right (show 1≤(2:ℕ) by omega),
      Nat.cast_ofNat,Nat.cast_one]
    linarith only [hbl,hl0,h3]
  · have ht3: 3≤(t:ℝ):= by exact_mod_cast (by omega: 3 ≤ t)
    have hsmall:= L77_m165 hn h t ht3 ht'
    have hm: ((min 2 (t.choose 2):ℕ):ℝ)≤2 := by
      exact_mod_cast (min_le_left 2 (t.choose 2))
    have hm':= mul_le_mul_of_nonneg_right hm (by linarith only [hl0] : 0 ≤ log n)
    have hlog2:= mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α:=ℝ) t)
    linarith only [hm',hsmall,hbl,hl0,h3,hlog2]
lemma L77_m167
    (V:Block n) (hv:V.card ≤ b) (S:Fam n) (f:Block n → ℝ)
    (C:ℝ) (hc: 0≤C) (t:ℕ) (ht: 2 ≤ t) (ht': 5*t < 4*b)
    (hs: ∀ U∈S, (U∩V).card = t)
    (hi: ∀ A∈V.powersetCard t, (∑ U∈S with U∩V = A, f U)≤C*((b:ℝ)/n)^t) :
    let w:= powN n (9/10)
    (∑ U∈S, pwr ((U∩V).card.choose 2)*w^(min 2 ((U∩V).card.choose 2))*f U)
≤C*(1/(2*(n:ℝ)*b)) := by
  intro w
  let r:= pwr (t.choose 2)*w^(min 2 (t.choose 2))
  have hr: 0 ≤ r:= by unfold r w powN pwr; positivity
  have h₁: (∑ U∈S, f U)≤((V.powersetCard t).card:ℝ)*(C*((b:ℝ)/n)^t) :=
    L77_m55 S _ (fun U => U∩V) f _ (fun U hu =>
      mem_powersetCard.mpr ⟨Finset.inter_subset_right,hs U hu⟩) hi
  have h₂: ((V.powersetCard t).card:ℝ)≤(b:ℝ)^t := by
    rw [card_powersetCard]
    exact_mod_cast ((Nat.choose_le_choose t hv).trans (Nat.choose_le_pow b t))
  calc
    _ = r * ∑ U∈S, f U := by
      rw [mul_sum]
      apply sum_congr rfl
      intro U hu
      rw [hs U hu]
    _ ≤ r*((b:ℝ)^t*(C*((b:ℝ)/n)^t)) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))) hr
    _ = C*((b:ℝ)^t*(r*((b:ℝ)/n)^t)):= by ring
    _≤_:= mul_le_mul_of_nonneg_left (L77_m166 hn h t ht ht') hc
lemma L77_m168
    (V:Block n) (hv:V.card ≤ b) (S:Fam n) (f:Block n → ℝ)
    (C:ℝ) (hc: 0≤C)
    (hs: ∀ U∈S, 5*(U∩V).card < 4*b)
    (h₀: (∑ U∈S with (U∩V).card < 2, f U)≤C)
    (hi: ∀ t, 2 ≤ t → 5*t < 4*b → ∀ A∈V.powersetCard t,
      (∑ U∈(S.filter fun U => ¬ (U∩V).card < 2).filter (fun U => (U∩V).card = t)
         with U∩V = A, f U)≤C*((b:ℝ)/n)^t) :
    let w:= powN n (9/10)
    (∑ U∈S, pwr ((U∩V).card.choose 2)*w^(min 2 ((U∩V).card.choose 2))*f U)
≤C+C*(1/(2*(n:ℝ))) := by
  intro w
  let g:= fun U:Block n => pwr ((U∩V).card.choose 2) *
    w^(min 2 ((U∩V).card.choose 2))*f U
  let low:= fun U:Block n => (U∩V).card < 2
  let T:= S.filter fun U => ¬ low U
  let J:= (Finset.range b).filter fun t => 2 ≤ t ∧ 5*t < 4*b
  have hL: (∑ U∈S with low U, g U)≤C := by
    refine le_trans (le_of_eq ?_) h₀
    apply sum_congr rfl
    intro U hu
    have hl: (U∩V).card < 2:= (mem_filter.mp hu).2
    have he:= Nat.choose_eq_zero_of_lt hl
    simp [g,he,pwr]
  have hj: ∀ U∈T, (U∩V).card∈J := by
    intro U hu
    obtain ⟨hm,hl⟩:= mem_filter.mp hu
    have ha:= hs U hm
    unfold low at hl
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ha⟩
  have hT: (∑ U∈T, g U)≤C*(1/(2*(n:ℝ))) := by
    refine le_trans (L77_m48 T (fun U => (U∩V).card) J hj g
      (fun _ => C*(1/(2*(n:ℝ)*b))) ?_) ?_
    · intro t ht
      obtain ⟨_,hl,hr⟩:= mem_filter.mp ht
      exact L77_m167 hn h V hv (T.filter fun U => (U∩V).card = t) f C hc t hl hr
        (fun _ hu => (mem_filter.mp hu).2) (hi t hl hr)
    · rw [sum_const,nsmul_eq_mul]
      have hcard:J.card ≤ b:= (card_le_card (filter_subset _ _)).trans (by simp)
      have hb:= L77_m140 hn h
      have hb0:= L77_m163 hn h
      have hn0:= (L77_m119 hn).1
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)) (le_of_eq ?_)
      field_simp
  change (∑ U∈S, g U)≤_
  rw [← sum_filter_add_sum_filter_not S low g]
  exact add_le_add hL hT
lemma L77_m169 (P:Fam n) :
    let w:= powN n (9/10)
    let f:= fun (A:Fam n) (U:Block n) =>
      pwr (∑ V∈A, (U∩V).card.choose 2)*w^(∑ V∈A, min 2 ((U∩V).card.choose 2))
    disj P → P.card ≤ n → (∀ V∈P, V.card ≤ b) →
    ∀ R:Block n, (∀ V∈P, Disjoint R V) →
    ∀ S:Fam n, (∀ U∈S, U.card = b ∧ R⊆U ∧ ∀ V∈P, 5*(U∩V).card < 4*b) →
    (∑ U∈S, f P U)≤(n.choose b:ℝ)*((b:ℝ)/n)^R.card*(1+(P.card:ℝ)/n) := by
  intro w f
  have hn0:= (L77_m119 hn).1
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ _ R _ S hs
    have he:= L77_m107 (L77_m164 hn h).1 hn0 R S fun U hu =>
      ⟨(hs U hu).1,(hs U hu).2.1⟩
    simpa [f,pwr] using he
  | @insert V P hv ih =>
    intro hd hP hsize R hr S hs
    have hV:V∈insert V P:= mem_insert_self _ _
    have hsub:P⊆insert V P:= fun _ hi => mem_insert_of_mem hi
    have hd': disj P:= fun _ h₁ _ h₂ hne => hd (hsub h₁) (hsub h₂) hne
    have hP':= (card_le_card hsub).trans hP
    have hsize': ∀ A∈P, A.card ≤ b:= fun A ha => hsize A (hsub ha)
    have hr': ∀ A∈P, Disjoint R A:= fun A ha => hr A (hsub ha)
    have hrV:= hr V hV
    have hrest (U) (hu:U∈S) : U.card = b ∧ R⊆U ∧ ∀ A∈P, 5*(U∩A).card < 4*b :=
      ⟨(hs U hu).1,(hs U hu).2.1,fun A ha => (hs U hu).2.2 A (hsub ha)⟩
    let C:= (n.choose b:ℝ)*((b:ℝ)/n)^R.card*(1+(P.card:ℝ)/n)
    have hC: 0≤C:= by unfold C; positivity
    have hlow: (∑ U∈S with (U∩V).card < 2, f P U)≤C :=
      ih hd' hP' hsize' R hr' _ (fun U hu => hrest U (mem_filter.mp hu).1)
    have hhigh: ∀ t, 2 ≤ t → 5*t < 4*b → ∀ A∈V.powersetCard t,
        (∑ U∈(S.filter fun U => ¬ (U∩V).card < 2).filter (fun U => (U∩V).card = t)
           with U∩V = A, f P U)≤C*((b:ℝ)/n)^t := by
      intro t _ _ A ha
      obtain ⟨hA,ht⟩:= mem_powersetCard.mp ha
      have hdis: ∀ B∈P, Disjoint (R∪A) B := by
        intro B hb
        have hne:V≠B:= fun he => hv (he.symm ▸ hb)
        have hdB:Disjoint V B:= hd hV (hsub hb) hne
        exact Finset.disjoint_union_left.mpr ⟨hr' B hb,Finset.disjoint_of_subset_left hA hdB⟩
      refine le_trans (ih hd' hP' hsize' (R∪A) hdis _ ?_) (le_of_eq ?_)
      · intro U hu
        obtain ⟨hm,he⟩:= mem_filter.mp hu
        have hU:U∈S:= (mem_filter.mp (mem_filter.mp hm).1).1
        obtain ⟨hc,hrU,hs'⟩:= hrest U hU
        refine ⟨hc,?_,hs'⟩
        intro a ha'
        rcases mem_union.mp ha' with hi|hi
        · exact hrU hi
        · rw [← he] at hi
          exact (mem_inter.mp hi).1
      · have hRA:Disjoint R A:= Finset.disjoint_of_subset_right hA hrV
        rw [card_union_of_disjoint hRA,ht,pow_add]
        unfold C
        ring
    have he:= L77_m168 hn h V (hsize V hV) S (f P) C hC
      (fun U hu => (hs U hu).2.2 V hV) hlow hhigh
    refine le_trans (le_of_eq ?_) (he.trans ?_)
    · apply sum_congr rfl
      intro U _
      unfold f pwr
      rw [sum_insert hv,sum_insert hv,pow_add,pow_add]
      ring
    · rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
      exact L77_m56 n P.card hn0 hP' _ (by positivity)
lemma L77_m170 (t:ℕ) (ht: 2 ≤ t)
    (ht': 5*t < 4*b) (r:ℝ) (hr: -92/100 ≤ r) (hr': t = 2 → -46/100 ≤ r) :
    8*nu n b*((2*(b:ℝ))^t*(((b:ℝ)/n)^t*pwr (t.choose 2))) ≤ powN n r := by
  have hn0:= (L77_m119 hn).1
  have hl0:= L77_m121 hn
  have hb:= L77_m140 hn h
  have hb0:= L77_m163 hn h
  obtain ⟨_,hbl,hbu⟩:= L77_m164 hn h
  have h2:= log_two_gt_d9
  have h3:= log_two_lt_d9
  have hpos: 0 ≤ log 2:= by linarith only [h2]
  have h8: log 8≤8:= log_le_self (by norm_num)
  have hl: 0 ≤ log n:= by linarith only [hl0]
  have hy:= mul_le_mul_of_nonneg_right h.2.2.2 hl
  have hrn:= mul_le_mul_of_nonneg_right hr hl
  rw [h.2.1]
  unfold powN pwr
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hn0,
      log_mul (by positivity) (by positivity),log_pow,
      log_mul (by norm_num) hb0.ne',
      log_mul (by positivity) (by positivity),log_pow,
      log_div hb0.ne' hn0.ne',log_pow,log_rpow hn0]
  by_cases ht2: t = 2
  · have hrt:= mul_le_mul_of_nonneg_right (hr' ht2) hl
    subst t
    rw [Nat.choose_self,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hbl,hl0,h3,h8,hrt,hy]
  · have ht3: 3≤(t:ℝ):= by exact_mod_cast (by omega: 3 ≤ t)
    have hsmall:= L77_m165 hn h t ht3 ht'
    linarith only [hsmall,hl0,h8,hrn,hy]
lemma L77_m171
    (v t:ℕ) (hv: v≤2*b) (hvt: t ≤ v) (ht: 2 ≤ t) (ht': 5*t < 4*b)
    (r:ℝ) (hr: -92/100 ≤ r) (hr': t = 2 → -46/100 ≤ r) :
    (v.choose t:ℝ)*(n-v).choose (b-t)*(8*pwr (t.choose 2)*(2:ℝ)^(-d b)) ≤
      powN n r := by
  have h₁: (v.choose t:ℝ)≤(2*(b:ℝ))^t := by
    exact_mod_cast ((Nat.choose_le_pow v t).trans (Nat.pow_le_pow_left hv t))
  have h₂: ((n-v).choose (b-t):ℝ)≤(n.choose b:ℝ)*((b:ℝ)/n)^t :=
    (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le_sub_left hvt n))).trans
      (L77_m106 (L77_m164 hn h).1 (L77_m119 hn).1 t (by omega))
  have h₃:= mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right h₃ (by unfold pwr; positivity)) ?_
  refine le_trans (le_of_eq ?_) (L77_m170 hn h t ht ht' r hr hr')
  unfold nu
  ring
lemma L77_m172 (B:Fam n)
    (hb: ∀ a∈B, a.card = 2) (D z:ℝ) (hd: ∀ x, num B (fun a => x∈a)≤D)
    (hd0: 0≤D) (hz:D ≤ powN n z) {e:Block n} (he: e.card = 2) :
    let T:= ((univ:Block n).powersetCard b).filter fun U => e⊆U
    (∑ a∈B, ∑ _U∈T with a≠e ∧ a∈pairs _U, (2:ℝ)^(-d b)) ≤ powN n (z-1.47) := by
  intro T
  simp_rw [sum_const,nsmul_eq_mul]
  rw [← sum_mul]
  let R:= B.filter fun a => ¬ Disjoint a e
  let N:= fun i => ((n-i).choose (b-i):ℝ)
  let t:= 2*(b:ℝ)/n
  have h6:= L77_m140 hn h
  have h4: 4 ≤ b:= by omega
  have hR: (R.card:ℝ)≤2*D := by
    have hr:= L77_m37 D B hd e
    rw [he,Nat.cast_ofNat] at hr
    exact hr
  have hB: (B.card:ℝ) ≤ n*D := by
    have hf:= L77_m37 D B hd univ
    have heq: (B.filter fun a => ¬ Disjoint a univ) = B := by
      apply filter_true_of_mem
      intro a ha
      obtain ⟨x,hx⟩:= card_pos.mp (by rw [hb a ha]; norm_num: 0 < a.card)
      exact not_disjoint_iff.mpr ⟨x,hx,mem_univ _⟩
    rw [heq,card_univ,Fintype.card_fin] at hf
    exact hf
  have hθ: theta n b = N 2*(2:ℝ)^(-d b) := by
    have ht:= L77_m30 he (by omega: 2 ≤ b)
    dsimp only at ht
    rw [L77_m29 _ _ _ (Finset.subset_univ _) (by omega),card_univ,
      Fintype.card_fin,he] at ht
    exact ht.symm
  let C:= fun a => T.filter fun U => a≠e ∧ a∈pairs U
  obtain ⟨h₃,h₄⟩:= L77_m105 (L77_m147 hn h).1 h4 (L77_m164 hn h).1
  have hc: (∑ a∈B, ((C a).card:ℝ))≤2*D*(N 2*t)+n*D*(N 2*t^2) := by
    calc
      _≤∑ a∈B, ((if ¬ Disjoint a e then N 3 else 0)+N 4) := by
        apply sum_le_sum
        intro a ha
        by_cases hne: a = e
        · simp only [C,hne,ne_eq,not_true_eq_false,false_and,filter_false,
            card_empty,Nat.cast_zero]
          split <;> unfold N <;> positivity
        have ht:C a = T.filter fun U => a∈pairs U:= by simp [C,hne]
        rw [ht,L77_m36 b he (hb a ha) (Ne.symm hne) h4]
        split
        · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        · rw [zero_add]
      _ = (R.card:ℝ)*N 3+B.card*N 4 := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
      _≤_:= add_le_add (mul_le_mul hR h₃ (by unfold N; positivity) (by positivity))
        (mul_le_mul hB h₄ (by unfold N; positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_right hc (by positivity: 0≤(2:ℝ)^(-d b))).trans ?_
  refine le_trans ?_ (L77_m157 hn h hz hd0)
  rw [hθ]
  exact le_of_eq (by unfold t; ring)
lemma L77_m173 (hr:RegularB b y H)
    {e:Block n} (he: e.card = 2) (hf: e∉inside H) :
    |localTheta b H e-theta n b| ≤ powN n (-0.95) := by
  have hb:= L77_m140 hn h
  have hc (a) (ha: a∈inside H) : a.card = 2 := by
    obtain ⟨U,_,hu⟩:= mem_biUnion.mp ha
    exact (mem_powersetCard.mp hu).2
  refine (L77_m34 H e he hf (by omega: 2 ≤ b)).2.2.trans ?_
  refine le_trans ?_ ((L77_m172 hn h (inside H) hc _ _ hr.1 (L77_m61 _ _) le_rfl he).trans
    (L77_m131 hn ?_))
  · apply sum_le_sum
    intro a ha
    have ne: a≠e:= fun eq => hf (eq ▸ ha)
    simp [ne]
  have h': max 0 y≤51/100:= max_le (by norm_num) h.2.2.2
  linarith only [h']
lemma L77_m174 (B:Fam n)
    (hb: ∀ a∈B, a.card = 2) (D z:ℝ) (hd: ∀ x, num B (fun a => x∈a)≤D)
    (hd0: 0≤D) (hz:D ≤ powN n z) {e:Block n} (he: e.card = 2)
    (S:Fam n) (hs: ∀ U∈S, U.card = b ∧ e⊆U ∧ ∃ a∈B, a≠e ∧ a∈pairs U) :
    (S.card:ℝ)*(2:ℝ)^(-d b) ≤ powN n (z-1.47) := by
  let T:= ((univ:Block n).powersetCard b).filter fun U => e⊆U
  let C:= fun a => T.filter fun U => a≠e ∧ a∈pairs U
  have hsub:S⊆B.biUnion C := by
    intro U hu
    obtain ⟨hc,he',a,ha,hne,hp⟩:= hs U hu
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,he'⟩,hne,hp⟩⟩
  have hsum: (S.card:ℝ)≤∑ a∈B, ((C a).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (t:= C))
  refine (mul_le_mul_of_nonneg_right hsum (by positivity: 0≤(2:ℝ)^(-d b))).trans ?_
  have ht:= L77_m172 hn h B hb D z hd hd0 hz he
  dsimp only at ht
  simp_rw [sum_const,nsmul_eq_mul] at ht
  rw [← sum_mul] at ht
  exact ht
lemma L77_m175
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    {e:Block n} (he: e.card = 2) (V:Block n) (hv:V.card = b)
    (S:Fam n) (hs: ∀ U∈S, U.card = b ∧ e⊆U ∧
      ∃ a∈W∪pairs V, a≠e ∧ a∈pairs U) :
    (S.card:ℝ)*(2:ℝ)^(-d b) ≤ powN n (-1.46) := by
  have hb:= (L77_m147 hn h).2.1
  have hb':= (L77_m147 hn h).2.2.1
  have hD: 2*(b:ℝ)+(b:ℝ)^2 ≤ powN n 0.01 := by
    have h3:= L77_m149 hn h (a:= 0.001) (c:= 0.01) (x:= 3) (by norm_num) (by norm_num)
    linarith only [hb,hb',h3]
  rw [show (-1.46:ℝ) = 0.01-1.47 by norm_num]
  refine L77_m174 hn h (W∪pairs V) ?_ _ _ ?_ (by positivity) hD he S hs
  · intro a ha
    exact (mem_union.mp ha).elim (fun hm => (hw a hm).1)
      (fun hm => (mem_powersetCard.mp hm).2)
  · intro x
    have h':= hd x
    unfold num at *
    rw [filter_union]
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add ?_ ?_
    · convert h' using 1
    · refine le_trans (b:= ((pairs V).card:ℝ)) ?_ ?_
      · apply Nat.cast_le.mpr
        exact @card_filter_le _ (pairs V) (fun a => x∈a) (fun _ => Classical.propDecidable _)
      rw [pairs,card_powersetCard,hv]
      exact_mod_cast Nat.choose_le_pow b 2
lemma L77_m176 (hr:RegularB b y H)
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    {e:Block n} (he: e.card = 2) (hf: e∉inside H) (V:Block n) (hv:V.card = b)
    (f:Block n → ℝ) (z:ℝ) (hz: |z|≤1)
    (hb: ∀ U∈ordinary b H, e∈free H U → |f U|≤16*(2:ℝ)^(-d b))
    (hg: ∀ U∈ordinary b H, e∈free H U →
      (∀ a∈W∪pairs V, a∈pairs U → a = e) →
      |f U-z*fair (free H U)|≤3*powN n (-0.99)*fair (free H U)) :
    |(∑ U∈ordinary b H with e∈free H U, f U)-z*theta n b| ≤ powN n (-0.94) := by
  let B:= fun U => ∃ a∈W∪pairs V, a≠e ∧ a∈pairs U
  let S:= (ordinary b H).filter fun U => e∈free H U
  let w:= (2:ℝ)^(-d b)
  have hbad: ((S.filter B).card:ℝ)*w ≤ powN n (-1.46) := by
    apply L77_m175 hn h W hw hd he V hv
    intro U hu
    obtain ⟨hs,ha⟩:= mem_filter.mp hu
    obtain ⟨ho,he'⟩:= mem_filter.mp hs
    exact ⟨(L77_m63 ho).1,(mem_powersetCard.mp (Finset.mem_sdiff.mp he').1).1,ha⟩
  have hl: localTheta b H e≤2*powN n (-0.48) := by
    have h6:= L77_m140 hn h
    exact (L77_m34 H e he hf (by omega: 2 ≤ b)).2.1.trans
      (mul_le_mul_of_nonneg_left (L77_m156 hn h).2 (by norm_num))
  have h₁: |(∑ U∈S, f U)-z*localTheta b H e| ≤
      3*powN n (-0.99)*localTheta b H e+18*(((S.filter B).card:ℝ)*w) := by
    change |(∑ U∈S, f U)-z*(∑ U∈S, fair (free H U))| ≤
      3*powN n (-0.99)*(∑ U∈S, fair (free H U))+_
    rw [show 18*(((S.filter B).card:ℝ)*w) = ∑ _U∈S.filter B, 18*w by
      rw [sum_const,nsmul_eq_mul]; ring,sum_filter (p:= B),
      mul_sum, mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro U hu
    obtain ⟨hu,ha⟩:= mem_filter.mp hu
    by_cases hh:B U
    · rw [if_pos hh]
      have hn': 0 ≤ fair (free H U):= by unfold fair pwr; positivity
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hn']
      have h': |z| * fair (free H U)≤2*w :=
        (mul_le_of_le_one_left hn' hz).trans (L77_m63 hu).2.2
      have ht:= mul_nonneg (L77_m61 n (-0.99)) hn'
      have hh': |f U|≤16*w:= hb U hu ha
      linarith only [ht,hh',h']
    · rw [if_neg hh,add_zero]
      exact hg U hu ha (fun a ha ha' => Classical.byContradiction fun hne => hh ⟨a,ha,hne,ha'⟩)
  have h₂: |z*localTheta b H e-z*theta n b| ≤ powN n (-0.95) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (L77_m173 hn h hr he hf)
  refine (abs_sub_le _ (z*localTheta b H e) _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃:= mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num: (0:ℝ)≤3) (L77_m61 n (-0.99)))
  rw [show 3*powN n (-0.99)*(2*powN n (-0.48)) =
    6*(powN n (-0.99)*powN n (-0.48)) by ring,L77_m132 hn] at h₃
  have h₄:= L77_m131 hn (by norm_num: (-0.99:ℝ)+(-0.48)≤-0.95)
  have h₅:= hbad.trans (L77_m131 hn (by norm_num: (-1.46:ℝ)≤-0.95))
  have h₆:= L77_m149 hn h (x:=25) (a:=-0.95) (c:=-0.94) (by norm_num) (by norm_num)
  linarith only [h₃,h₄,h₅,h₆]
lemma L77_m177
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ)) (hc: (W.card:ℝ) ≤ powN n 1.01) :
    let I:= L77_m97 b H W
    let v:= fun U => fair (free H U)
    let m:= ∑ i∈I, v i
    let a:= ∑ e∈W, localTheta b H e
    m ≤ powN n 0.54 ∧ |a-m| ≤ powN n (-0.44) := by
  intro I v m a
  have h6:= L77_m140 hn h
  have hb: 2 ≤ b:= by omega
  have heq: m = ∑ e∈W, ∑ i∈I with e∈free H i, v i := by
    rw [L77_m21 W I (free H) v]
    apply sum_congr rfl
    intro i hi
    rw [Finset.inter_comm, (mem_filter.mp hi).2,Nat.cast_one,one_mul]
  have he (e) (he: e∈W) :
      0 ≤ localTheta b H e-(∑ i∈I with e∈free H i, v i) ∧
      localTheta b H e-(∑ i∈I with e∈free H i, v i)≤2*powN n (-1.46) := by
    let S:= ((ordinary b H).filter fun i => e∈free H i) \ (I.filter fun i => e∈free H i)
    have hsub: (I.filter fun i => e∈free H i) ⊆
        (ordinary b H).filter fun i => e∈free H i :=
      filter_subset_filter _ (filter_subset _ _)
    have hr: localTheta b H e-(∑ i∈I with e∈free H i, v i) =
        ∑ i∈S, v i:= (sum_sdiff_eq_sub hsub).symm
    rw [hr]
    refine ⟨sum_nonneg fun i _ => by unfold v fair pwr; positivity,?_⟩
    by_cases hs:S.Nonempty
    · have ho (i) (hi: i∈S):= (mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      obtain ⟨V,hv⟩:= hs
      have hbad: (S.card:ℝ)*(2:ℝ)^(-d b) ≤ powN n (-1.46) := by
        apply L77_m175 hn h W hw hd (hw e he).1 V (L77_m63 (ho V hv)).1
        intro i hi
        obtain ⟨h₁,h₂⟩:= Finset.mem_sdiff.mp hi
        obtain ⟨ho',he'⟩:= mem_filter.mp h₁
        refine ⟨(L77_m63 ho').1,(mem_powersetCard.mp (Finset.mem_sdiff.mp he').1).1,?_⟩
        by_contra! hnot
        apply h₂
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨ho',?_⟩,he'⟩
        apply card_eq_one.mpr
        refine ⟨e,eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨he',he⟩,?_⟩⟩
        intro a ha
        obtain ⟨ha',haw⟩:= mem_inter.mp ha
        exact Classical.byContradiction fun hne =>
          hnot a (mem_union_left _ haw) hne (Finset.mem_sdiff.mp ha').1
      refine (sum_le_sum fun i hi => (L77_m63 (ho i hi)).2.2).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hbad (by norm_num)
    · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
      exact mul_nonneg (by norm_num) (L77_m61 _ _)
  have hl: 0 ≤ a-m ∧ a-m≤(W.card:ℝ)*(2*powN n (-1.46)) := by
    unfold a
    rw [heq,← sum_sub_distrib]
    exact ⟨sum_nonneg fun e he' => (he e he').1, by
      simpa only [sum_const,nsmul_eq_mul] using
        sum_le_sum fun e he' => (he e he').2⟩
  rw [abs_of_nonneg hl.1]
  constructor
  · refine (sub_nonneg.mp hl.1).trans ((L77_m35 H W hb hw).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hc (L77_m156 hn h).2
      (L77_m156 hn h).1 (L77_m61 _ _)) (zero_le_two: (0:ℝ)≤2)).trans ?_
    rw [L77_m132 hn]
    exact L77_m149 hn h (by norm_num) (by norm_num)
  · refine hl.2.trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (L77_m61 _ _))
      (zero_le_two: (0:ℝ)≤2)).trans ?_
    rw [L77_m132 hn]
    exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m178 (hr:RegularB b y H)
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hc: (W.card:ℝ) ≤ powN n 1.01) :
    let I:= L77_m97 b H W
    (∑ i∈I, fair (free H i)*((pairs i∩inside H).card:ℝ)) ≤ powN n 0.07 := by
  intro I
  let v:= fun i => fair (free H i)*((pairs i∩inside H).card:ℝ)
  have heq: (∑ i∈I, v i) = ∑ e∈W, ∑ i∈I with e∈free H i, v i := by
    rw [L77_m21 W I (free H) v]
    apply sum_congr rfl
    intro i hi
    rw [Finset.inter_comm,(mem_filter.mp hi).2,Nat.cast_one,one_mul]
  change (∑ i∈I, v i)≤_
  rw [heq]
  have hu (e) (he: e∈W) : (∑ i∈I with e∈free H i, v i) ≤
      2*powN n (-0.95) := by
    let S:= I.filter fun i => e∈free H i
    let R:= S.filter fun i => (pairs i∩inside H).Nonempty
    have ho (i) (hi: i∈S):= (mem_filter.mp (mem_filter.mp hi).1).1
    have hbad: (R.card:ℝ)*(2:ℝ)^(-d b) ≤ powN n (-0.95) := by
      rw [show (-0.95:ℝ) = 0.52-1.47 by norm_num]
      refine L77_m174 hn h (inside H) ?_ _ _ hr.1 (L77_m61 _ _) ?_ (hw e he).1 R ?_
      · intro a ha
        obtain ⟨U,_,ha⟩:= mem_biUnion.mp ha
        exact (mem_powersetCard.mp ha).2
      · exact L77_m131 hn (by
          have h': max 0 y≤51/100:= max_le (by norm_num) h.2.2.2
          linarith only [h'])
      · intro i hi
        obtain ⟨hi,a,ha⟩:= mem_filter.mp hi
        obtain ⟨ha,ha'⟩:= mem_inter.mp ha
        exact ⟨(L77_m63 (ho i hi)).1,(mem_powersetCard.mp
          (Finset.mem_sdiff.mp (mem_filter.mp hi).2).1).1,
          a,ha',fun heq => (hw e he).2 (heq ▸ ha'),ha⟩
    have heq': (∑ i∈S, v i) = ∑ i∈R, v i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hn'
      have hh: ¬ (pairs i∩inside H).Nonempty :=
        fun hh => hn' (mem_filter.mpr ⟨hi,hh⟩)
      simp [v,not_nonempty_iff_eq_empty.mp hh]
    rw [heq']
    have hh (i) (hi: i∈R) : v i≤2*(2:ℝ)^(-d b) := by
      obtain ⟨_,h1,h2⟩:= L77_m63 (ho i (mem_filter.mp hi).1)
      exact (mul_le_of_le_one_right (by unfold fair pwr; positivity)
        (by exact_mod_cast h1: ((pairs i∩inside H).card:ℝ)≤1)).trans h2
    refine (sum_le_sum hh).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbad (by norm_num)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (L77_m61 _ _))
    (zero_le_two: (0:ℝ)≤2)).trans ?_
  rw [L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m179 (hr:RegularB b y H)
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hc: (W.card:ℝ) ≤ powN n 1.01) :
    let I:= L77_m97 b H W
    let R:= fun T:Fam n =>
      fair T*(-1+((T.card:ℝ)-(T∩W).card/2)*theta n b)
    |(∑ i∈I, R (free H i \ W))-(∑ i∈I, R (free H i)) +
      (∑ e∈W, penalty b H e)| ≤ powN n (-0.38) := by
  intro I R
  let m:= ∑ i∈I, fair (free H i)
  let a:= ∑ e∈W, localTheta b H e
  let f:= ∑ i∈I, fair (free H i)*((pairs i∩inside H).card:ℝ)
  have hma: |a-m| ≤ powN n (-0.44):= (L77_m177 hn h W hw hd hc).2
  have hf: f ≤ powN n 0.07:= L77_m178 hn h hr W hw hc
  have hf0: 0 ≤ f:= sum_nonneg fun _ _ => by unfold fair pwr; positivity
  have ha: |a-(W.card:ℝ)*theta n b| ≤ powN n 0.06 := by
    unfold a
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he =>
      L77_m173 hn h hr (hw e he).1 (hw e he).2).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (L77_m61 _ _)).trans ?_
    rw [L77_m132 hn]
    exact L77_m131 hn (by norm_num)
  obtain ⟨hθ,ht⟩:= L77_m156 hn h
  have h1: theta n b≤1:= ht.trans
    (rpow_lt_one_of_one_lt_of_neg (L77_m120 hn) (by norm_num)).le
  have h2:= mul_le_mul (L77_m147 hn h).2.2.2.1 ht hθ (L77_m61 _ _)
  rw [L77_m132 hn] at h2
  have h3:= h2.trans (rpow_lt_one_of_one_lt_of_neg (L77_m120 hn) (by norm_num)).le
  have h4: |1-(d b-1.5)*theta n b|≤3 := by
    have h5: 0 ≤ d b*theta n b:= mul_nonneg (by unfold d; positivity) hθ
    apply abs_le.mpr
    constructor <;> linarith only [h1,h3,hθ,h5]
  have h6:= mul_le_mul hma h4 (abs_nonneg _) (L77_m61 _ _)
  have h7:= mul_le_mul ha ht hθ (L77_m61 _ _)
  have h8:= mul_le_mul hf ht hθ (L77_m61 _ _)
  rw [L77_m132 hn] at h7 h8
  have h9:= h7.trans (L77_m131 hn (by norm_num: (0.06:ℝ)+ -0.48≤-0.4))
  have h10:= h8.trans (L77_m131 hn (by norm_num: (0.07:ℝ)+ -0.48≤-0.4))
  have h11:= L77_m131 hn (by norm_num: (-0.44:ℝ)≤-0.4)
  have h12:= L77_m149 hn h (x:=5) (a:=-0.4) (c:=-0.38) (by norm_num) (by norm_num)
  rw [L77_m102,L77_m22]
  change |m*(-1+(d b-1.5)*theta n b)-f*theta n b+
    (a*(1-(d b-1)*theta n b)+W.card*(theta n b)^2/2)|≤_
  rw [show m*(-1+(d b-1.5)*theta n b)-f*theta n b+
      (a*(1-(d b-1)*theta n b)+W.card*(theta n b)^2/2) =
      (a-m)*(1-(d b-1.5)*theta n b) -
      (a-W.card*theta n b)*theta n b/2-f*theta n b by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg hθ,abs_of_nonneg (mul_nonneg hf0 hθ),
    abs_of_pos (zero_lt_two: (0:ℝ) < 2)]
  linarith only [h6,h9,h10,h11,h12,L77_m61 n (-0.4)]
lemma L77_m180 (t:ℕ) (ht: 4*b≤5*t) :
    1.59*log n≤(t:ℝ)*log 2 := by
  have hn0:= (L77_m119 hn).1
  have h2:= log_nonneg (one_le_two: (1:ℝ)≤2)
  have ht': 4*((b-1:ℕ):ℝ)≤5*(t:ℝ):= by exact_mod_cast (by omega: 4*(b-1)≤5*t)
  have hmul:= mul_le_mul_of_nonneg_right ht' h2
  have hd:= L77_m133 hn h
  unfold powN pwr at hd
  have hlog:= log_le_log (by positivity) hd
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hn0.ne',
    log_pow,log_rpow hn0] at hlog
  linarith only [hlog,log_nonneg (L77_m120 hn).le,h2,hmul]
lemma L77_m181 (t l:ℕ) (ht: 4*b≤5*t)
    (hl: 2 ≤ l) :
    (b:ℝ)^l*(n:ℝ)^l*(4/pwr (t*l)) ≤ powN n (-113/100) := by
  have hn0:= (L77_m119 hn).1
  have hl0:= L77_m121 hn
  have hb0:= L77_m163 hn h
  have h4: log 4≤4:= log_le_self (by norm_num)
  have hbl:= (L77_m164 hn h).2.1
  have hlo:= L77_m180 hn h t ht
  have hmain: log b+log n-(t:ℝ)*log 2≤-57/100*log n := by
    linarith only [hlo,hl0,hbl]
  have hstep:= mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (α:= ℝ) l)
  have hlast:= mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ l by exact_mod_cast hl)
    (by linarith only [hl0] : 0 ≤ log n)
  unfold powN pwr
  apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hn0 _)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by norm_num) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_mul,log_rpow hn0]
  linarith only [hstep,hlast,h4,hl0]
lemma L77_m182
    (t v:ℕ) (hv: v ≤ b) (ht: 4*b≤5*t) (ht': t+2 ≤ b) :
    (v.choose t:ℝ)*(n-v).choose (b-t)*(4/pwr (t*(b-t))) ≤ powN n (-113/100) := by
  have h₁: v.choose t ≤ b^(b-t) := by
    refine (Nat.choose_le_choose t hv).trans ?_
    rw [← Nat.choose_symm (by omega: t ≤ b)]
    exact Nat.choose_le_pow _ _
  have h₂: (n-v).choose (b-t) ≤ n^(b-t) :=
    (Nat.choose_le_choose _ (Nat.sub_le _ _)).trans (Nat.choose_le_pow _ _)
  have h₃: (v.choose t:ℝ)*(n-v).choose (b-t)≤(b:ℝ)^(b-t)*(n:ℝ)^(b-t) := by
    exact_mod_cast Nat.mul_le_mul h₁ h₂
  exact (mul_le_mul_of_nonneg_right h₃ (show 0≤4/pwr (t*(b-t)) by unfold pwr; positivity)).trans
    (L77_m181 hn h t (b-t) ht (by omega))
lemma L77_m183
    (P:Fam n) (hp:Legal b H M K r P) (p:Block n → ℝ)
    (hp': ∀ e, |p e-1/2|≤(L n)^6/n) (V:Block n) (hv:V∈P)
    (S:Fam n) (hs:S⊆ordinary b H)
    (hs': ∀ U∈S, 4*b≤5*(U∩V).card ∧ (U∩V).card+2 ≤ b) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (free H U \ (inside P \ inside H)))≤(b:ℝ)*powN n (-113/100) := by
  intro q
  let J:= (Finset.range b).filter fun t => 4*b≤5*t ∧ t+2 ≤ b
  have hj: ∀ U∈S, (U∩V).card∈J := by
    intro U hu
    obtain ⟨h₁,h₂⟩:= hs' U hu
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h₁,h₂⟩
  have hV:V.card ≤ b := by
    have:= ((L77_m108 hp).2.1 V hv).2
    omega
  have hpos: 0 ≤ powN n (-113/100):= rpow_nonneg (Nat.cast_nonneg _) _
  refine le_trans (L77_m48 S (fun U => (U∩V).card) J hj _
    (fun _ => powN n (-113/100)) ?_) ?_
  · intro t ht
    obtain ⟨_,hl,hr⟩:= mem_filter.mp ht
    let A:= S.filter fun U => (U∩V).card = t
    have hA:A.card≤V.card.choose t*(n-V.card).choose (b-t) := by
      apply L77_m47
      intro U hu
      obtain ⟨hm,hc⟩:= mem_filter.mp hu
      have ht':= (Finset.mem_sdiff.mp (hs hm)).1
      exact ⟨(mem_powersetCard.mp (Finset.mem_sdiff.mp ht').1).2,hc⟩
    have hA': (A.card:ℝ)≤(V.card.choose t:ℝ)*(n-V.card).choose (b-t) := by
      exact_mod_cast hA
    refine le_trans ?_ (L77_m182 hn h t V.card hV hl hr)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hA' (by unfold pwr; positivity))
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro U hu
    obtain ⟨hm,hc⟩:= mem_filter.mp hu
    have hle:= L77_m146 hn h P hp p hp' V hv U (hs hm)
    dsimp only at hle
    rw [hc] at hle
    exact hle
  · rw [sum_const,nsmul_eq_mul]
    have hcard:J.card ≤ b:= (card_le_card (filter_subset _ _)).trans (by simp)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hpos
lemma L77_m184
    (P:Fam n) (hp:Legal b H M K r P) (p:Block n → ℝ)
    (hp': ∀ e, |p e-1/2|≤(L n)^6/n)
    (S:Fam n) (hs:S⊆ordinary b H)
    (hs': ∀ U∈S, ∃ V∈P, 4*b≤5*(U∩V).card ∧ (U∩V).card+2 ≤ b) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (free H U \ (inside P \ inside H))) ≤ powN n (-1/10) := by
  intro q
  let f:= fun U => allOn q (free H U \ (inside P \ inside H))
  let A:= fun V:Block n => S.filter fun U => 4*b≤5*(U∩V).card ∧ (U∩V).card+2 ≤ b
  have h₁ (V) (hv:V∈P) : (∑ U∈A V, f U)≤(b:ℝ)*powN n (-113/100) :=
    L77_m183 hn h P hp p hp' V hv (A V)
      (fun _ hu => hs (mem_filter.mp hu).1) (fun _ hu => (mem_filter.mp hu).2)
  have h₂: (∑ U∈S, f U)≤∑ V∈P, ∑ U∈A V, f U := by
    unfold A
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro U hu
    obtain ⟨V,hv,hc⟩:= hs' U hu
    have hf: 0 ≤ f U:= prod_nonneg fun e _ => (L77_m124 hn p hp' e).1
    refine le_trans ?_ (single_le_sum ?_ hv)
    · rw [if_pos hc]
    · intro V' _
      split
      · exact hf
      · exact le_rfl
  refine (h₂.trans (sum_le_sum h₁)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hpos: 0 ≤ powN n (-113/100):= rpow_nonneg (Nat.cast_nonneg _) _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (L77_m112 P hp))
    (mul_nonneg (Nat.cast_nonneg b) hpos)).trans (L77_m148 hn h)
lemma L77_m185
    (P:Fam n) (hp:Legal b H M K r P) (p:Block n → ℝ)
    (hp': ∀ e, |p e-1/2|≤(L n)^6/n) (X:Fam n) :
    let c:= b-1
    let W:= inside P \ inside H
    let q:= L77_m96 p
    let I:= L77_m97 b H W
    let J:= (ordinary b H \ (I∪X)).filter fun U => ¬ Disjoint (free H U) W
    let R:= ((P.filter fun V => V.card = c) ×ˢ (univ:Block n)).image
      fun uv => insert uv.2 uv.1
    let v:= fun U => allOn q (free H U \ W)
    let B:= (ordinary b H).filter fun U => 2≤(free H U∩W).card ∧
      ∀ V∈P, 5*(U∩V).card < 4*b
    X⊆R → (r c:ℝ)*n/pwr c≤X.card/pwr c+3*powN n (-44/100) →
    (∑ U∈B, v U) ≤ powN n (-1/10) →
      (∑ U∈J, v U)≤14*powN n (-1/10) := by
  intro c W q I J R v B hx hc hsmall
  let full:= fun U:Block n => ∃ V∈P, V.card = b-1 ∧ V⊆U
  let high:= fun U:Block n => ∃ V∈P, 4*b≤5*(U∩V).card
  let D:= J.filter fun U => ¬ full U
  have hj: ∀ U∈J, U∈ordinary b H \ X ∧ 2≤(free H U∩W).card :=
    L77_m100 b H W X
  have h₁: (∑ U∈J with full U, v U)≤12*powN n (-44/100) :=
    L77_m145 hn h P hp p hp' X (J.filter full)
      (fun U hu => (hj U (mem_filter.mp hu).1).1)
      (fun _ hu => (mem_filter.mp hu).2) hx hc
  have hd (U) (hu:U∈D) : U∈ordinary b H ∧ 2≤(free H U∩W).card ∧ ¬ full U := by
    obtain ⟨hm,hn'⟩:= mem_filter.mp hu
    obtain ⟨ho,hc'⟩:= hj U hm
    exact ⟨(Finset.mem_sdiff.mp ho).1,hc',hn'⟩
  have h₂: (∑ U∈D with high U, v U) ≤ powN n (-1/10) := by
    apply L77_m184 hn h P hp p hp'
    · exact fun U hu => (hd U (mem_filter.mp hu).1).1
    · intro U hu
      obtain ⟨hm,hh⟩:= mem_filter.mp hu
      exact L77_m117 P hp U hh (hd U hm).2.2
  have h₃: (∑ U∈D with ¬ high U, v U) ≤ powN n (-1/10) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hsmall
    · intro U hu
      obtain ⟨hm,hh⟩:= mem_filter.mp hu
      obtain ⟨ho,hc',_⟩:= hd U hm
      refine mem_filter.mpr ⟨ho,hc',?_⟩
      intro V hv
      by_contra! hh'
      exact hh ⟨V,hv,hh'⟩
    · intro _ _ _
      exact prod_nonneg fun e _ => (L77_m124 hn p hp' e).1
  have he: (∑ U∈J, v U) =
      (∑ U∈J with full U, v U) +
      ((∑ U∈D with high U, v U)+(∑ U∈D with ¬ high U, v U)) := by
    rw [sum_filter_add_sum_filter_not D high v]
    exact (sum_filter_add_sum_filter_not J full v).symm
  have h₄: powN n (-44/100) ≤ powN n (-1/10) :=
    rpow_le_rpow_of_exponent_le (L77_m120 hn).le (by norm_num)
  rw [he]
  linarith only [h₁,h₂,h₃,h₄]
lemma L77_m186
    (t l a:ℕ) (ht: 4*b≤5*t) (ha: a ≤ t/2) (hl: 1 ≤ l+a) :
    (b:ℝ)^a*((b:ℝ)^(l+a)*(n:ℝ)^l)*(8/pwr (t*l+a*(t-2-a))) ≤
      powN n (-54/100) := by
  have hn0:= (L77_m119 hn).1
  have hl0:= L77_m121 hn
  have hb:= L77_m140 hn h
  have hb0:= L77_m163 hn h
  have h2:= log_two_gt_d9
  have h3:= log_two_lt_d9
  have h8: log 8≤8:= log_le_self (by norm_num)
  have hbl:= (L77_m164 hn h).2.1
  have hlo:= L77_m180 hn h t ht
  have hmain: log b+log n-(t:ℝ)*log 2≤-55/100*log n := by
    linarith only [hlo,hl0,hbl]
  have hta: (t:ℝ)≤2*((t-2-a:ℕ):ℝ)+4 :=
    by exact_mod_cast (by omega: t≤2*(t-2-a)+4)
  have hma:= mul_le_mul_of_nonneg_right hta (by linarith only [h2] : 0 ≤ log 2)
  have ha': 2*log b-((t-2-a:ℕ):ℝ)*log 2≤-55/100*log n := by
    linarith only [hlo,hl0,h3,hbl,hma]
  have hstep:= mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (α:= ℝ) l)
  have hstep':= mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:= ℝ) a)
  have hlast:= mul_le_mul_of_nonneg_right (show (1:ℝ)≤(l:ℝ)+a by exact_mod_cast hl)
    (by linarith only [hl0] : 0 ≤ log n)
  unfold powN pwr
  apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hn0 _)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_div (by norm_num) (by positivity),log_pow,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,log_rpow hn0]
  linarith only [hstep,hstep',hlast,h8,hl0]
lemma L77_m187
    (v t a:ℕ) (ht: 4*b≤5*t) (ht': t ≤ b) (ha: a ≤ t/2) (ha': t = b → 1 ≤ a) :
    (b.choose a:ℝ)*((b.choose (t-a):ℝ)*(n-v).choose (b-t)) *
      (8*pwr (t.choose 2-a*(t-2-a))*(2:ℝ)^(-d b)) ≤ powN n (-54/100) := by
  have hb:= L77_m140 hn h
  have h₁: (b.choose a:ℝ)≤(b:ℝ)^a:= by exact_mod_cast Nat.choose_le_pow b a
  have h₂: (b.choose (t-a):ℝ)≤(b:ℝ)^(b-t+a) := by
    rw [← Nat.choose_symm (by omega: t-a ≤ b),show b-(t-a) = b-t+a by omega]
    exact_mod_cast Nat.choose_le_pow b (b-t+a)
  have h₃: ((n-v).choose (b-t):ℝ)≤(n:ℝ)^(b-t) := by
    exact_mod_cast ((Nat.choose_le_choose (b-t) (Nat.sub_le _ _)).trans (Nat.choose_le_pow _ _))
  have h₄:= mul_le_mul h₂ h₃ (Nat.cast_nonneg _) (by positivity)
  have h₅:= mul_le_mul h₁ h₄ (by positivity) (by positivity)
  have hl: 1≤(b-t)+a := by
    by_cases he: t = b
    · have:= ha' he
      omega
    · omega
  exact (mul_le_mul h₅ (L77_m60 b t a ht' (by omega) ha) (by unfold pwr; positivity)
    (by positivity)).trans (L77_m186 hn h t (b-t) a ht ha hl)
lemma L77_m188 {x y a c:ℝ}
    (hx: x≤100000) (h0: 0 ≤ x) (hy: y ≤ powN n 0.001) (hac: 0.001+(0.001+a) ≤ c) :
    x*y*powN n a ≤ powN n c := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (L77_m61 _ _)) h0).trans ?_
  rw [L77_m132 hn]
  exact L77_m149 hn h hx hac
lemma L77_m189 (t:ℕ)
    (ht: 4*b≤5*t) (ht': t < b) (ht₂: 2 ≤ t) :
    (b.choose t:ℝ)*(n-b).choose (b-t)*(8*pwr (t.choose 2)*(2:ℝ)^(-d b)) ≤
      powN n (-92/100) := by
  have hk: 8*pwr (t.choose 2)*(2:ℝ)^(-d b)≤8/pwr (t*(b-t)) := by
    simpa using (L77_m60 b t 0 ht'.le ht₂ (Nat.zero_le _))
  refine le_trans (mul_le_mul_of_nonneg_left hk (by positivity)) ?_
  by_cases h₀: t+2 ≤ b
  · have h₁: 2*powN n (-113/100) ≤ powN n (-92/100) :=
      L77_m149 hn h (by norm_num) (by norm_num)
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left (L77_m182 hn h t b le_rfl ht h₀) (zero_le_two: (0:ℝ)≤2)).trans h₁)
  · have h₁: b-t = 1:= by omega
    have h₂: b.choose t = b := by
      rw [← Nat.choose_symm ht'.le,h₁,Nat.choose_one_right]
    rw [h₁,mul_one,h₂,Nat.choose_one_right]
    have h₃: (b:ℝ) * ↑(n-b)≤(b:ℝ)*n :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_right h₃ (by unfold pwr; positivity)) ?_
    rw [show t = b-1 by omega]
    have h₄: (4*(b:ℝ))*powN n (-99/100) ≤ powN n (-92/100) :=
      L77_m188 hn h (by norm_num) (by norm_num) (L77_m147 hn h).2.2.1 (by norm_num)
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left (L77_m133 hn h) (by positivity: (0:ℝ)≤4*b)).trans h₄)
lemma L77_m190 (t:ℕ)
    (ht: 2 ≤ t) (ht': t < b) (r:ℝ) (hr: -92/100 ≤ r) (hr': t = 2 → -46/100 ≤ r) :
    (b.choose t:ℝ)*(n-b).choose (b-t)*(8*pwr (t.choose 2)*(2:ℝ)^(-d b)) ≤
      powN n r := by
  by_cases h₀: 5*t < 4*b
  · exact L77_m171 hn h b t (by omega) ht'.le ht h₀ r hr hr'
  · exact (L77_m189 hn h t (by omega) ht' ht).trans
      (rpow_le_rpow_of_exponent_le (L77_m120 hn).le hr)
lemma L77_m191 (j:ℕ)
    (hj: 2 ≤ j) (r:ℝ) (hr: -92/100 ≤ r) (hr': j≤2 → -46/100 ≤ r) :
    (∑ t∈Finset.Icc j (b-1), (b.choose t:ℝ)*(n-b).choose (b-t) *
        (8*pwr (t.choose 2)*(2:ℝ)^(-d b))) ≤ powN n (r+1/100) := by
  have hb:= L77_m140 hn h
  have hn0:= (L77_m119 hn).1
  have h₁: (b:ℝ)*powN n r ≤ powN n (r+1/100) := by
    refine (mul_le_mul_of_nonneg_right (L77_m147 hn h).2.2.1 (L77_m61 _ r)).trans ?_
    rw [L77_m132 hn]
    exact L77_m131 hn (by linarith only)
  have hc: (Finset.Icc j (b-1)).card ≤ b:= by rw [Nat.card_Icc]; omega
  have hpos: 0 ≤ powN n r:= rpow_nonneg hn0.le _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hpos).trans h₁)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro t ht
  obtain ⟨hl,hu⟩:= mem_Icc.mp ht
  exact L77_m190 hn h t (hj.trans hl) (by omega) r hr (fun eq => hr' (hl.trans eq.le))
lemma L77_m192 :
    (b:ℝ)*powN n (-46/100)+2*((2*(b:ℝ))*((b:ℝ)*powN n (-54/100))) ≤
      powN n (-45/100) := by
  obtain ⟨_,h₂,h₁,_⟩:= L77_m147 hn h
  have h₃: 2*(b:ℝ)*powN n (-46/100) ≤ powN n (-45/100) :=
    L77_m188 hn h (by norm_num) (by norm_num) h₁ (by norm_num)
  have h₄: 8*(b:ℝ)^2*powN n (-54/100) ≤ powN n (-45/100) :=
    L77_m188 hn h (by norm_num) (by norm_num) h₂ (by norm_num)
  linarith only [h₃,h₄]
end
section
variable (hn: cutoff ≤ n) (h:Dense n b y)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
include hn h hp
lemma L77_m193
    (hloss:BitLoss) (P:Fam n) (hP: admB b H P) (A:Fam n) :
    let q:= L77_m96 p
    let W:= inside P \ inside H
    let F:= fun U => if U∈A then free H U \ W else free H U
    let C:= fun R => ∀ U∈tests b H, ¬ F U⊆R
    let J:= (ordinary b H \ A).filter fun U => ¬ Disjoint (free H U) W
    let v:= fun U => allOn q (free H U \ W)
    (∀ i∈tests b H, (F i).Nonempty) →
    (∑ i∈J, v i)≤14*powN n (-1/10) →
    exp (-32*powN n (-1/10))*probBits q C ≤ avoidMass b H W p := by
  intro q W F C J v hf hj
  let D:= (exceptional b H).filter fun i => ¬ Disjoint (free H i) W
  have hq:= L77_m124 hn p hp
  have hd:Disjoint J D:= Finset.disjoint_left.mpr fun i hi hi' =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (mem_filter.mp hi).1).1).2 (mem_filter.mp hi').1
  have hm: (∑ i∈J∪D, v i)≤16*powN n (-1/10) := by
    rw [sum_union hd]
    exact (add_le_add hj (L77_m139 hn h P hP p hp)).trans (le_of_eq (by ring))
  have ha:= L77_m19 hq hloss (tests b H) F hf (J∪D) (fun i => free H i \ W) hm (L77_m128 hn)
  dsimp only at ha
  rw [← mul_assoc,show (-2:ℝ)*16 = -32 by norm_num] at ha
  rw [L77_m6]
  refine ha.trans (L77_m10 hq ?_)
  intro R hr i hi he
  by_cases hi': i∈A
  · apply hr.1 i hi
    rwa [show F i = free H i \ W from if_pos hi']
  by_cases ht:Disjoint (free H i) W
  · apply hr.1 i hi
    rw [show F i = free H i from if_neg hi']
    exact fun a ha => he (Finset.mem_sdiff.mpr ⟨ha,Finset.disjoint_left.mp ht ha⟩)
  refine hr.2 i ?_ he
  by_cases hm: i∈exceptional b H
  · exact mem_union_right _ (mem_filter.mpr ⟨hm,ht⟩)
  exact mem_union_left _ (mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hm⟩,hi'⟩,ht⟩)
lemma L77_m194
    {U:Block n} (ht:U∈tests b H) {T:Fam n}
    (hsub:T⊆free H U) (hcard: 2≤T.card) :
    allOn (fun a => if a∈pairs (univ:Block n) then p a else 0) T≤1/2 := by
  obtain ⟨hv,hd⟩:= L77_m20 b H ht ∅
  have hs:T⊆free H U \ ∅ :=
    fun a ha => Finset.mem_sdiff.mpr ⟨hsub ha,notMem_empty a⟩
  have hc: (T.card:ℝ)≤4*(b:ℝ)^2 :=
    ((Nat.cast_le (α:= ℝ)).mpr (card_le_card hs)).trans hd
  apply L77_m138 hn h _ T hc hcard
  intro a ha
  rw [if_pos (hv (hs ha))]
  exact hp a
lemma L77_m195
    {U:Block n} (ho:U∈ordinary b H)
    (E T:Fam n) (he:E⊆free H U) (hd: (free H U \ E).card≤1)
    (t:ℕ) (ht: (pairs U∩T).card ≤ t) :
    let q:= L77_m96 p
    allOn q (E \ T)≤8*pwr t*(2:ℝ)^(-d b) := by
  intro q
  obtain ⟨hu,hn'⟩:= Finset.mem_sdiff.mp ho
  have hc:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2
  have h1: (pairs U∩inside H).card≤1 := by
    have ha: ¬ 2≤(pairs U∩inside H).card :=
      fun h' => hn' (mem_filter.mpr ⟨hu,h'⟩)
    omega
  have h2: (free H U).card+(pairs U∩inside H).card = b.choose 2 := by
    rw [free, card_sdiff_add_card_inter, pairs, card_powersetCard,hc]
  have h3:= card_sdiff_of_subset he
  have h4:= card_sdiff_add_card_inter E T
  have h5:E∩T⊆pairs U∩T := by
    intro a ha
    obtain ⟨ha,hT⟩:= mem_inter.mp ha
    exact mem_inter.mpr ⟨(Finset.mem_sdiff.mp (he ha)).1,hT⟩
  have h6:= (card_le_card h5).trans ht
  have h7: b.choose 2≤(E \ T).card+t+2:= by omega
  have hpow:= pow_le_pow_right₀ (one_le_two: (1:ℝ)≤2) h7
  rw [pow_add,pow_add] at hpow
  obtain ⟨hs,hc'⟩:= L77_m20 b H hu ∅
  have hsub:E \ T⊆free H U \ ∅ :=
    fun a ha => Finset.mem_sdiff.mpr ⟨he (Finset.mem_sdiff.mp ha).1,notMem_empty a⟩
  have hcard: ((E \ T).card:ℝ)≤4*(b:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans hc'
  have hp': ∀ e∈E \ T, |q e-1/2|≤(L n)^6/n := by
    intro e he'
    unfold q L77_m96
    rw [if_pos (hs (hsub he'))]
    exact hp e
  apply (L77_m137 hn h q _ hcard hp').trans
  unfold fair pwr d
  rw [rpow_neg zero_le_two, rpow_natCast]
  field_simp
  linarith only [hpow]
lemma L77_m196
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V:Block n) (T:Fam n) (ht:T⊆pairs V)
    (J:Finset ℕ) (hj: ∀ U∈S, (U∩V).card∈J) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤
      ∑ t∈J, (V.card.choose t:ℝ)*(n-V.card).choose (b-t) *
        (8*pwr (t.choose 2)*(2:ℝ)^(-d b)) := by
  intro q
  refine L77_m48 S (fun U => (U∩V).card) J hj _ _ ?_
  intro t _
  let I:= S.filter fun U => (U∩V).card = t
  have hi:I.card≤V.card.choose t*(n-V.card).choose (b-t) := by
    apply L77_m47
    intro U hu
    obtain ⟨hu,hc⟩:= mem_filter.mp hu
    have ht':U∈tests b H:= (Finset.mem_sdiff.mp (hs hu)).1
    exact ⟨(mem_powersetCard.mp (Finset.mem_sdiff.mp ht').1).2,hc⟩
  have hi': (I.card:ℝ)≤(V.card.choose t:ℝ)*(n-V.card).choose (b-t) := by
    exact_mod_cast hi
  have hpos: 0≤8*pwr (t.choose 2)*(2:ℝ)^(-d b) := by
    unfold pwr
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi' hpos)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro U hu
  obtain ⟨hu,hc⟩:= mem_filter.mp hu
  have hsub: pairs U∩T⊆pairs (U∩V) := by
    intro e hm
    obtain ⟨hu',ht'⟩:= mem_inter.mp hm
    obtain ⟨he',hc'⟩:= mem_powersetCard.mp hu'
    have hv:= (mem_powersetCard.mp (ht ht')).1
    exact mem_powersetCard.mpr
      ⟨fun _ hi => mem_inter.mpr ⟨he' hi,hv hi⟩,hc'⟩
  have hle:= card_le_card hsub
  rw [show (pairs (U∩V)).card = t.choose 2 by rw [pairs, card_powersetCard,hc]] at hle
  exact L77_m195 hn h p hp (hs hu) (E U) T (he U hu).1 (he U hu).2 _ hle
lemma L77_m197
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V:Block n) (hv:V.card = b) (T:Fam n) (ht:T⊆pairs V)
    (hh: ∀ U∈S, U≠V ∧ ¬ Disjoint (E U) T) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤
      ∑ t∈Finset.Icc 2 (b-1), (b.choose t:ℝ)*(n-b).choose (b-t) *
        (8*pwr (t.choose 2)*(2:ℝ)^(-d b)) := by
  intro q
  have hj: ∀ U∈S, (U∩V).card∈Finset.Icc 2 (b-1) := by
    intro U hu
    obtain ⟨hne,hh'⟩:= hh U hu
    have ht':U∈tests b H:= (Finset.mem_sdiff.mp (hs hu)).1
    have hc:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp ht').1).2
    obtain ⟨e,he',het⟩:= not_disjoint_iff.mp hh'
    obtain ⟨hsub,hc'⟩:= mem_powersetCard.mp
      (Finset.mem_sdiff.mp ((he U hu).1 he')).1
    have heV:= (mem_powersetCard.mp (ht het)).1
    have hsub': e⊆U∩V:= fun _ hi => mem_inter.mpr ⟨hsub hi,heV hi⟩
    have hle:= card_le_card hsub'
    have hlt: (U∩V).card < b := by
      by_contra! hge
      have heq:U∩V = U:= eq_of_subset_of_card_le Finset.inter_subset_left
        (hc.le.trans hge)
      have heq':U∩V = V:= eq_of_subset_of_card_le Finset.inter_subset_right
        (hv.le.trans hge)
      exact hne (heq.symm.trans heq')
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h':= L77_m196 hn h p hp S hs E he V T ht _ hj
  rw [hv] at h'
  exact h'
lemma L77_m198
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V W:Block n) (hv:V.card = b) (hw:W.card = b) (hvw: (V∩W).card = 2)
    (T:Fam n) (ht:T⊆pairs V∪pairs W)
    (J:Finset ℕ) (hj: ∀ U∈S, (U∩(V∪W)).card∈J)
    (ho: ∀ U∈S, U≠W ∧ (U∩(V \ W)).card≤(U∩(W \ V)).card) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤
      ∑ t∈J, ∑ a∈Finset.Icc (if t = b then 1 else 0) (t/2),
        (b.choose a:ℝ)*((b.choose (t-a):ℝ)*(n-(V∪W).card).choose (b-t)) *
        (8*pwr (t.choose 2-a*(t-2-a))*(2:ℝ)^(-d b)) := by
  intro q
  have hc (U) (hu:U∈S) : U.card = b := by
    have hu':U∈tests b H:= (Finset.mem_sdiff.mp (hs hu)).1
    exact (mem_powersetCard.mp (Finset.mem_sdiff.mp hu').1).2
  refine L77_m48 S (fun U => (U∩(V∪W)).card) J hj _ _ ?_
  intro t _
  let I:= S.filter fun U => (U∩(V∪W)).card = t
  have hk (U) (hu:U∈I) : (U∩(V \ W)).card ∈
      Finset.Icc (if t = b then 1 else 0) (t/2) := by
    obtain ⟨hu,hc'⟩:= mem_filter.mp hu
    rw [← hc']
    exact (L77_m50 U V W hw hvw (hc U hu) (ho U hu).1 (ho U hu).2).2.2
  refine L77_m48 I (fun U => (U∩(V \ W)).card) _ hk _ _ ?_
  intro a _
  let Ls:= I.filter fun U => (U∩(V \ W)).card = a
  have hi:Ls.card ≤ b.choose a*(b.choose (t-a)*(n-(V∪W).card).choose (b-t)) := by
    apply L77_m51 Ls V W hv hw t a
    intro U hu
    obtain ⟨hu,ha⟩:= mem_filter.mp hu
    obtain ⟨hu,hc'⟩:= mem_filter.mp hu
    exact ⟨hc U hu,hc',ha⟩
  have hi': (Ls.card:ℝ) ≤
      (b.choose a:ℝ)*((b.choose (t-a):ℝ)*(n-(V∪W).card).choose (b-t)) := by
    exact_mod_cast hi
  have hpos: 0≤8*pwr (t.choose 2-a*(t-2-a))*(2:ℝ)^(-d b) := by
    unfold pwr
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi' hpos)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro U hu
  obtain ⟨hu,ha⟩:= mem_filter.mp hu
  obtain ⟨hu,hc'⟩:= mem_filter.mp hu
  have hh: (pairs U∩T).card ≤ t.choose 2-a*(t-2-a) := by
    have hs': (U∩(V∪W)).card-2-(U∩(V \ W)).card≤(U∩(W \ V)).card :=
      (L77_m50 U V W hw hvw (hc U hu) (ho U hu).1 (ho U hu).2).2.1
    have hle: (pairs U∩T).card+(U∩(V \ W)).card*(U∩(W \ V)).card ≤
        (U∩(V∪W)).card.choose 2:= L77_m52 U V W T ht
    rw [hc',ha] at hs' hle
    have hmul:= Nat.mul_le_mul_left a hs'
    omega
  exact L77_m195 hn h p hp (hs hu) _ _ (he U hu).1 (he U hu).2 _ hh
lemma L77_m199
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V W:Block n) (hv:V.card = b) (hw:W.card = b) (hvw: (V∩W).card = 2)
    (T:Fam n) (ht:T⊆pairs V∪pairs W)
    (J:Finset ℕ) (hj: ∀ U∈S, (U∩(V∪W)).card∈J)
    (ho: ∀ U∈S, U≠V ∧ U≠W) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤
      2*(∑ t∈J, ∑ a∈Finset.Icc (if t = b then 1 else 0) (t/2),
        (b.choose a:ℝ)*((b.choose (t-a):ℝ)*(n-(V∪W).card).choose (b-t)) *
        (8*pwr (t.choose 2-a*(t-2-a))*(2:ℝ)^(-d b))) := by
  intro q
  let Ls:= fun U:Block n => (U∩(V \ W)).card≤(U∩(W \ V)).card
  let I:= S.filter Ls
  let K:= S.filter fun U => ¬ Ls U
  have hI:I⊆S:= filter_subset _ _
  have hK:K⊆S:= filter_subset _ _
  have h₁:= L77_m198 hn h p hp I (fun _ hi => hs (hI hi)) E (fun U hi => he U (hI hi))
    V W hv hw hvw T ht J (fun U hi => hj U (hI hi))
    (fun U hi => ⟨(ho U (hI hi)).2,(mem_filter.mp hi).2⟩)
  have hwv: (W∩V).card = 2:= by rw [Finset.inter_comm]; exact hvw
  have ht':T⊆pairs W∪pairs V:= by rw [Finset.union_comm]; exact ht
  have hj' (U) (hu:U∈K) : (U∩(W∪V)).card∈J := by
    rw [Finset.union_comm]
    exact hj U (hK hu)
  have ho' (U) (hu:U∈K) : U≠V ∧ (U∩(W \ V)).card≤(U∩(V \ W)).card := by
    have hx: ¬ (U∩(V \ W)).card≤(U∩(W \ V)).card:= (mem_filter.mp hu).2
    exact ⟨(ho U (hK hu)).1,by omega⟩
  have h₂:= L77_m198 hn h p hp K (fun _ hk => hs (hK hk)) E (fun U hk => he U (hK hk))
    W V hw hv hwv T ht' J hj' ho'
  rw [Finset.union_comm W V] at h₂
  rw [← sum_filter_add_sum_filter_not S Ls, two_mul]
  exact add_le_add h₁ h₂
lemma L77_m200
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V:Block n) (hv:V.card = b) (T:Fam n) (ht:T⊆pairs V)
    (hh: ∀ U∈S, U≠V ∧ ¬ Disjoint (E U) T) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤
      powN n (-45/100) := by
  intro q
  have hh':= L77_m191 hn h 2 (by norm_num) (-46/100) (by norm_num) (by norm_num)
  rw [show (-46/100:ℝ)+1/100 = -45/100 by norm_num] at hh'
  exact (L77_m197 hn h p hp S hs E he V hv T ht hh).trans hh'
lemma L77_m201
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V:Block n) (hv:V.card = b) (T:Fam n) (ht:T⊆pairs V)
    (hh: ∀ U∈S, (U∩V).card∈Finset.Icc 3 (b-1)) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤
      powN n (-91/100) := by
  intro q
  have hh':= L77_m191 hn h 3 (by norm_num) (-92/100) (by norm_num) (by norm_num)
  rw [show (-92/100:ℝ)+1/100 = -91/100 by norm_num] at hh'
  have hle:= L77_m196 hn h p hp S hs E he V T ht _ hh
  rw [hv] at hle
  exact hle.trans hh'
lemma L77_m202
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V W:Block n) (hv:V.card = b) (hw:W.card = b) (hvw: (V∩W).card = 2)
    (T:Fam n) (ht:T⊆pairs V∪pairs W)
    (hj: ∀ U∈S, 4*b≤5*(U∩(V∪W)).card)
    (ho: ∀ U∈S, U≠V ∧ U≠W) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T))≤2*((2*(b:ℝ))*((b:ℝ)*powN n (-54/100))) := by
  intro q
  let J:= (Finset.range (b+1)).filter fun t => 4*b≤5*t
  have hb:= L77_m140 hn h
  have hm: ∀ U∈S, (U∩(V∪W)).card∈J := by
    intro U hu
    have ht':= (Finset.mem_sdiff.mp (hs hu)).1
    have hc:U.card = b:= (mem_powersetCard.mp (Finset.mem_sdiff.mp ht').1).2
    have hle: (U∩(V∪W)).card≤U.card:= card_le_card Finset.inter_subset_left
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hj U hu⟩
  have hp0: 0 ≤ powN n (-54/100):= rpow_nonneg (Nat.cast_nonneg _) _
  have hJ:J.card≤2*b :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_range]; omega)
  have hJ': (J.card:ℝ)≤2*(b:ℝ):= by exact_mod_cast hJ
  refine (L77_m199 hn h p hp S hs E he V W hv hw hvw T ht J hm ho).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hJ' (by positivity))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro t ht
  obtain ⟨hr,hl⟩:= mem_filter.mp ht
  have htb: t ≤ b:= by have:= mem_range.mp hr; omega
  have hI: (Finset.Icc (if t = b then 1 else 0) (t/2)).card ≤ b := by
    have hs':Finset.Icc (if t = b then 1 else 0) (t/2)⊆Finset.range b := by
      intro a ha
      have hta:= (mem_Icc.mp ha).2
      exact mem_range.mpr (by omega)
    simpa using card_le_card hs'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) hp0)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  obtain ⟨ha',ha''⟩:= mem_Icc.mp ha
  apply L77_m187 hn h _ t a hl htb ha''
  intro hc
  rwa [if_pos hc] at ha'
lemma L77_m203
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V W:Block n) (hv:V.card = b) (hw:W.card = b) (hvw: (V∩W).card = 2)
    (T:Fam n) (ht:T⊆pairs V∪pairs W)
    (hj: ∀ U∈S, 2≤(U∩(V∪W)).card ∧ 5*(U∩(V∪W)).card < 4*b) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T))≤(b:ℝ)*powN n (-46/100) := by
  intro q
  let J:= (Finset.range b).filter fun t => 2 ≤ t ∧ 5*t < 4*b
  have hm: ∀ U∈S, (U∩(V∪W)).card∈J := by
    intro U hu
    obtain ⟨hl,hr⟩:= hj U hu
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hr⟩
  have hp0: 0 ≤ powN n (-46/100):= rpow_nonneg (Nat.cast_nonneg _) _
  have hJ:J.card ≤ b:= (card_le_card (filter_subset _ _)).trans (by simp)
  have hT:T⊆pairs (V∪W) := by
    intro e he
    rcases mem_union.mp (ht he) with hv'|hw'
    · obtain ⟨hs',hc⟩:= mem_powersetCard.mp hv'
      exact mem_powersetCard.mpr ⟨fun _ hi => mem_union.mpr (Or.inl (hs' hi)),hc⟩
    · obtain ⟨hs',hc⟩:= mem_powersetCard.mp hw'
      exact mem_powersetCard.mpr ⟨fun _ hi => mem_union.mpr (Or.inr (hs' hi)),hc⟩
  refine (L77_m196 hn h p hp S hs E he (V∪W) T hT J hm).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) hp0)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro t ht
  obtain ⟨hr,hl,hd⟩:= mem_filter.mp ht
  have hcard:= card_union_add_card_inter V W
  have htb:= mem_range.mp hr
  exact L77_m171 hn h _ t (by omega) (by omega) hl hd (-46/100) (by norm_num) (by norm_num)
lemma L77_m204
    (S:Fam n) (hs:S⊆ordinary b H)
    (E:Block n → Fam n) (he: ∀ U∈S, E U⊆free H U ∧ (free H U \ E U).card≤1)
    (V W:Block n) (hv:V.card = b) (hw:W.card = b) (hvw: (V∩W).card = 2)
    (T:Fam n) (ht:T⊆pairs V∪pairs W)
    (ho: ∀ U∈S, U≠V ∧ U≠W ∧ ¬ Disjoint (E U) T) :
    let q:= L77_m96 p
    (∑ U∈S, allOn q (E U \ T)) ≤ powN n (-45/100) := by
  intro q
  let Ls:= fun U:Block n => 5*(U∩(V∪W)).card < 4*b
  let I:= S.filter Ls
  let A:= S.filter fun U => ¬ Ls U
  have hi:I⊆S:= filter_subset _ _
  have ha:A⊆S:= filter_subset _ _
  have hj (U) (hu:U∈I) : 2≤(U∩(V∪W)).card ∧ 5*(U∩(V∪W)).card < 4*b := by
    refine ⟨?_,(mem_filter.mp hu).2⟩
    obtain ⟨e,he',het⟩:= not_disjoint_iff.mp (ho U (hi hu)).2.2
    obtain ⟨hsub,hc⟩:= mem_powersetCard.mp
      (Finset.mem_sdiff.mp ((he U (hi hu)).1 he')).1
    have hsub': e⊆U∩(V∪W) := by
      intro a ha'
      refine mem_inter.mpr ⟨hsub ha',mem_union.mpr ?_⟩
      rcases mem_union.mp (ht het) with hV|hW
      · exact Or.inl ((mem_powersetCard.mp hV).1 ha')
      · exact Or.inr ((mem_powersetCard.mp hW).1 ha')
    rw [← hc]
    exact card_le_card hsub'
  have hI:= L77_m203 hn h p hp I (fun _ h' => hs (hi h')) E (fun U h' => he U (hi h'))
    V W hv hw hvw T ht hj
  have hA:= L77_m202 hn h p hp A (fun _ h' => hs (ha h')) E (fun U h' => he U (ha h'))
    V W hv hw hvw T ht
    (fun U hu => by have hh: ¬ 5*(U∩(V∪W)).card < 4*b:= (mem_filter.mp hu).2; omega)
    (fun U hu => ⟨(ho U (ha hu)).1,(ho U (ha hu)).2.1⟩)
  rw [← sum_filter_add_sum_filter_not S Ls]
  exact (add_le_add hI hA).trans (L77_m192 hn h)
lemma L77_m205
    {U:Block n} (hu:U∈tests b H) (T:Fam n) (ht:T⊆pairs U) :
    let q:= L77_m96 p
    |allOn q T-fair T| ≤ powN n (-0.99)*fair T ∧ allOn q T≤2*fair T := by
  intro q
  have hc: (T.card:ℝ)≤4*(b:ℝ)^2 := by
    have hc:= card_le_card ht
    rw [pairs,card_powersetCard,L77_m62 hu] at hc
    have h': (T.card:ℝ)≤(b:ℝ)^2:= by exact_mod_cast hc.trans (Nat.choose_le_pow b 2)
    linarith only [h',sq_nonneg (b:ℝ)]
  have hq (e) (he: e∈T) : |q e-1/2|≤(L n)^6/n := by
    have h': e∈pairs (univ:Block n) :=
      mem_powersetCard.mpr ⟨Finset.subset_univ _,(mem_powersetCard.mp (ht he)).2⟩
    simpa only [q,L77_m96,if_pos h'] using hp e
  have h':= L77_m136 hn h q T hc hq
  rw [show (-99/100:ℝ) = -0.99 by norm_num] at h'
  exact ⟨h',L77_m137 hn h q T hc hq⟩
lemma L77_m206
    {U:Block n} (hu:U∈tests b H)
    (T:Fam n) (he: (free H U∩T).card = 1) :
    let q:= L77_m96 p
    |(allOn q (free H U \ T)-allOn q (free H U))-fair (free H U)| ≤
      3*powN n (-0.99)*fair (free H U) := by
  intro q
  have hs: free H U⊆pairs U:= sdiff_subset
  have hh:= (L77_m205 hn h p hp hu (free H U) hs).1
  have ht:= (L77_m205 hn h p hp hu (free H U \ T) (sdiff_subset.trans hs)).1
  have hq:= L77_m70 (show free H U \ T⊆free H U from sdiff_subset)
  rw [show free H U \ (free H U \ T) = free H U∩T by
    ext; simp,he,show pwr 1 = 2 by norm_num [pwr]] at hq
  rw [hq] at ht
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]
lemma L77_m207
    {U:Block n} (hu:U∈tests b H) (T:Fam n) (ht:T⊆pairs U)
    (hc: b-1≤T.card) :
    let q:= L77_m96 p
    allOn q T ≤ powN n (-1.99) := by
  intro q
  refine (L77_m205 hn h p hp hu T ht).2.trans (le_trans ?_ (L77_m161 hn h))
  unfold fair pwr
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hc)
lemma L77_m208
    (X:Fam n) (hx:X⊆ordinary b H) (hc: (X.card:ℝ)≤2*(n:ℝ)^2) :
    let q:= L77_m96 p
    |∑ i∈X, allOn q (free H i)| ≤ powN n (-1) := by
  intro q
  have hq:= L77_m124 hn p hp
  rw [abs_of_nonneg (sum_nonneg fun i _ => L77_m65 q hq (free H i))]
  have hh (i) (hi: i∈X) : allOn q (free H i) ≤ powN n (-1.99)*powN n (-1.99) := by
    refine (L77_m205 hn h p hp (Finset.mem_sdiff.mp (hx hi)).1
      (free H i) sdiff_subset).2.trans ?_
    refine le_trans ?_ (mul_self_le_mul_self (by unfold pwr; positivity) (L77_m161 hn h))
    have ht:= pow_le_pow_right₀ (by norm_num: 1≤(2:ℝ)) (L77_m74 (le_trans (by norm_num) (L77_m140 hn h)) (hx hi))
    rw [two_mul,pow_add] at ht
    unfold fair pwr
    rw [← mul_div_assoc,mul_one,div_mul_div_comm]
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) ht
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,L77_m132 hn]
  refine (mul_le_mul_of_nonneg_right hc (L77_m61 _ _)).trans ?_
  rw [mul_assoc,show (n:ℝ)^2 = powN n 2 by norm_num [powN],L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m209
    {i:Block n} (hi: i∈tests b H)
    (T V U:Fam n) (ht:T⊆pairs i) (hc: (T∩V).card≤1) :
    let q:= L77_m96 p
    allOn q (T \ (V∪U))≤8*allOn q (T \ U) := by
  intro q
  have hs:T \ (V∪U)⊆T \ U := by
    intro a ha
    simp only [Finset.mem_sdiff,mem_union,not_or] at *
    exact ⟨ha.1,ha.2.2⟩
  have hh: ((T \ U) \ (T \ (V∪U))).card≤1 := by
    refine (card_le_card ?_).trans hc
    intro a ha
    simp only [Finset.mem_sdiff,mem_union,mem_inter] at ha ⊢
    tauto
  have h1:= (L77_m205 hn h p hp hi _ (hs.trans (sdiff_subset.trans ht))).2
  have h2:= (abs_le.mp (L77_m205 hn h p hp hi (T \ U) (sdiff_subset.trans ht)).1).1
  have h3: powN n (-0.99)≤1/2 := by
    have hl:= L77_m131 hn (by norm_num: (-0.99:ℝ)≤-1/10)
    linarith only [hl,L77_m128 hn]
  have h4:= mul_le_mul_of_nonneg_right h3 (show 0 ≤ fair (T \ U) by unfold fair pwr; positivity)
  linarith only [h1,h2,h4,L77_m71 hs hh]
lemma L77_m210
    (R:Fam n) (hr:R⊆ordinary b H)
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (hm: ∀ i∈R, (free H i \ E i).card≤1)
    (i k:Block n) (hi: i∈R) (hk: k∈tests b H)
    (S:Fam n) (hj: ∀ j∈S, j∈R ∧ i≠j ∧ k≠j ∧
      (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)) :
    let q:= L77_m96 p
    (∑ j∈S, allOn q (E j \ (E i∪E k)))≤9*powN n (-45/100) := by
  intro q
  have ht (j) : E j⊆pairs j:= (hs j).trans sdiff_subset
  let D:= fun j => Disjoint (E j) (E k)
  let T:= S.filter D
  let U:= S.filter (fun j => ¬ D j)
  have ht':T⊆R:= fun j h => (hj j (mem_filter.mp h).1).1
  have hu':U⊆R:= fun j h => (hj j (mem_filter.mp h).1).1
  have h₁: (∑ j∈T, allOn q (E j \ (E i∪E k))) ≤ powN n (-45/100) := by
    have he (j) (hj: j∈T) : E j \ (E i∪E k) = E j \ E i := by
      ext a
      have hd: a∈E j → a∉E k:= fun ha => Finset.disjoint_left.mp (mem_filter.mp hj).2 ha
      simp only [Finset.mem_sdiff,mem_union]
      tauto
    rw [sum_congr rfl (fun j hj => congrArg (allOn q) (he j hj))]
    refine L77_m200 hn h p hp T (ht'.trans hr) E (fun j hj =>
      ⟨hs j,hm j (ht' hj)⟩) i (L77_m63 (hr hi)).1 (E i) (ht i) ?_
    intro j h'
    obtain ⟨_,hne,_,_,hd⟩:= hj j (mem_filter.mp h').1
    exact ⟨hne.symm,hd⟩
  have h₂: (∑ j∈U, allOn q (E j \ (E i∪E k)))≤8*powN n (-45/100) := by
    have h':= L77_m200 hn h p hp U (hu'.trans hr) E (fun j hj =>
      ⟨hs j,hm j (hu' hj)⟩) k (L77_m62 hk) (E k) (ht k)
      (fun j h' => ⟨(hj j (mem_filter.mp h').1).2.2.1.symm,(mem_filter.mp h').2⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by norm_num: (0:ℝ)≤8))
    rw [mul_sum]
    apply sum_le_sum
    intro j h'
    have hc:= (hj j (mem_filter.mp h').1).2.2.2.1
    apply L77_m209 hn h p hp (Finset.mem_sdiff.mp (hr (hu' h'))).1 _ _ _ (ht j)
    rw [Finset.inter_comm]
    exact L77_m77 hc (ht i) (ht j)
  rw [← sum_filter_add_sum_filter_not S D]
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))
lemma L77_m211
    (R:Fam n) (hr:R⊆ordinary b H)
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (hm: ∀ i∈R, (free H i \ E i).card≤1)
    (sel:Block n → Block n → Prop)
    (hsel: ∀ i j, sel i j → i∈R ∧ j∈R ∧ i≠j ∧ (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i))
    (k:Block n) (hk: k∈tests b H) :
    let q:= L77_m96 p
    let S:= tests b H
    let P:= fun i => i≠k ∧ ¬ Disjoint (E k) (E i)
    let M:= fun i j => if sel i j ∧ P i ∧ k≠j then allOn q (E i∪E j∪E k) else 0
    (∑ i∈S, ∑ j∈S, M i j)≤9*allOn q (E k)*(powN n (-45/100))^2 := by
  intro q S P M
  let A:= R.filter P
  let r:= powN n (-45/100)
  have hq:= L77_m124 hn p hp
  have ha:A⊆S:= (filter_subset _ _).trans (hr.trans sdiff_subset)
  have hrow (i) (hi: i∈A) :
      (∑ j∈S, M i j) ≤ allOn q (E k)*allOn q (E i \ E k)*(9*r) := by
    let B:= S.filter fun j => sel i j ∧ P i ∧ k≠j
    have h₁: (∑ j∈S, M i j) = ∑ j∈B, allOn q (E i∪E j∪E k) := by
      rw [sum_filter]
    have hh (j) (hj: j∈B) : j∈R ∧ i≠j ∧ k≠j ∧
        (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i) := by
      obtain ⟨_,hs',_,hne⟩:= mem_filter.mp hj
      obtain ⟨_,hr',hi',hf⟩:= hsel i j hs'
      exact ⟨hr',hi',hne,hf⟩
    have h₂:= L77_m210 hn h p hp R hr E hs hm i k (mem_filter.mp hi).1 hk B hh
    rw [h₁,L77_m66,Finset.union_comm (E k)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (L77_m65 _ hq _))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [L77_m66,Finset.union_right_comm]
  have hne: (∑ i∈S, ∑ j∈S, M i j) = ∑ i∈A, ∑ j∈S, M i j := by
    symm
    apply sum_subset ha
    intro i hi hn'
    apply sum_eq_zero
    intro j _
    exact if_neg fun h' => hn' (mem_filter.mpr ⟨(hsel i j h'.1).1,h'.2.1⟩)
  have h₃: (∑ i∈A, allOn q (E i \ E k)) ≤ r := by
    refine L77_m200 hn h p hp A ((filter_subset _ _).trans hr)
      E (fun i hi => ⟨hs i,hm i (mem_filter.mp hi).1⟩) k (L77_m62 hk)
      (E k) ((hs k).trans sdiff_subset) ?_
    intro i hi
    obtain ⟨_,hne,hh⟩:= mem_filter.mp hi
    exact ⟨hne,fun hh' => hh hh'.symm⟩
  rw [hne]
  refine (sum_le_sum hrow).trans ?_
  rw [← sum_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (L77_m65 _ hq _))
    (mul_nonneg (by norm_num: (0:ℝ)≤9) (L77_m61 _ _))).trans ?_
  exact le_of_eq (by unfold r; ring)
lemma L77_m212
    (R:Fam n) (hr:R⊆ordinary b H)
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (hm: ∀ i∈R, (free H i \ E i).card≤1)
    (sel:Block n → Block n → Prop)
    (hsel: ∀ i j, sel i j → i∈R ∧ j∈R ∧ i≠j ∧ (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i))
    (hsym: ∀ i j, sel i j → sel j i)
    (k:Block n) (hk: k∈tests b H) :
    let q:= L77_m96 p
    let S:= tests b H
    let K:= fun i j => if sel i j ∧ i≠k ∧ k≠j ∧ ¬ Disjoint (E k) (E i∪E j) then
      allOn q (E i∪E j∪E k) else 0
    (∑ i∈S, ∑ j∈S, K i j)≤18*allOn q (E k)*(powN n (-45/100))^2 := by
  intro q S K
  let P:= fun i => i≠k ∧ ¬ Disjoint (E k) (E i)
  let M:= fun i j => if sel i j ∧ P i ∧ k≠j then allOn q (E i∪E j∪E k) else 0
  have hq:= L77_m124 hn p hp
  have h0 (i j) : 0≤M i j := by
    unfold M
    split
    · exact L77_m65 _ hq _
    · exact le_rfl
  have hh (i j) : K i j≤M i j+M j i := by
    unfold K
    split
    · rename_i ha
      obtain ⟨hs',hi,hj,hd⟩:= ha
      by_cases hh': ¬ Disjoint (E k) (E i)
      · refine le_add_of_le_of_nonneg ?_ (h0 _ _)
        exact (if_pos (show sel i j ∧ P i ∧ k≠j from ⟨hs',⟨hi,hh'⟩,hj⟩)).symm.le
      · have hj': ¬ Disjoint (E k) (E j) :=
          fun h' => hd (Finset.disjoint_union_right.mpr ⟨not_not.mp hh',h'⟩)
        refine le_add_of_nonneg_of_le (h0 _ _) ?_
        rw [Finset.union_comm (E i)]
        exact (if_pos (show sel j i ∧ P j ∧ k≠i from
          ⟨hsym i j hs',⟨hj.symm,hj'⟩,hi.symm⟩)).symm.le
    · exact add_nonneg (h0 _ _) (h0 _ _)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hh i j).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => M j i)]
  have hle: (∑ i∈S, ∑ j∈S, M i j)≤9*allOn q (E k)*(powN n (-45/100))^2 :=
    L77_m211 hn h p hp R hr E hs hm sel hsel k hk
  linarith only [hle]
lemma L77_m213
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (k:Block n) (hk: k∈tests b H) (hkw:Disjoint (E k) W)
    (S:Fam n) (hj: ∀ i∈S, i∈ordinary b H ∧ (free H i∩W).card = 1 ∧
      (free H i \ E i).card≤1 ∧ (i∩k).card = 2 ∧ ¬ Disjoint (E i) (E k)) :
    let q:= L77_m96 p
    (∑ i∈S, allOn q (E i \ E k)) ≤ powN n (-1.4) := by
  intro q
  let v:= fun i => allOn q (E i \ E k)
  have ht:E k⊆pairs k:= (hs k).trans sdiff_subset
  have hh (e) (he: e∈E k) : (∑ i∈S with e∈E i, v i) ≤ powN n (-1.45) := by
    let B:= S.filter fun i => e∈E i
    have h2:= (mem_powersetCard.mp (ht he)).2
    have hbad: (B.card:ℝ)*(2:ℝ)^(-d b) ≤ powN n (-1.46) := by
      apply L77_m175 hn h W hw hd h2 k (L77_m62 hk)
      intro i hi
      obtain ⟨hi,he'⟩:= mem_filter.mp hi
      obtain ⟨ho,hm,_⟩:= hj i hi
      obtain ⟨a,ha⟩:= card_pos.mp (show 0 < (free H i∩W).card by omega)
      obtain ⟨ha,hwa⟩:= mem_inter.mp ha
      exact ⟨(L77_m63 ho).1,(mem_powersetCard.mp (Finset.mem_sdiff.mp
        (hs i he')).1).1,a,mem_union_left _ hwa,
        fun h' => Finset.disjoint_left.mp hkw he (h' ▸ hwa),(Finset.mem_sdiff.mp ha).1⟩
    have h₁ (i) (hi: i∈B) : v i≤16*(2:ℝ)^(-d b) := by
      obtain ⟨ho,_,hm,hi',_⟩:= hj i (mem_filter.mp hi).1
      have hle:= L77_m195 hn h p hp ho (E i) (E k) (hs i) hm 1
        (L77_m77 hi' (Finset.Subset.refl _) ht)
      simpa only [pwr,pow_one,show (8:ℝ)*2=16 by norm_num] using hle
    refine (sum_le_sum h₁).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hbad (by norm_num: (0:ℝ)≤16)).trans
      (L77_m149 hn h (by norm_num) (by norm_num))
  have h₁: (∑ i∈S, v i)≤∑ e∈E k, ∑ i∈S with e∈E i, v i := by
    rw [L77_m21]
    apply sum_le_sum
    intro i hi
    obtain ⟨_,_,_,_,hh'⟩:= hj i hi
    obtain ⟨e,hi',hk'⟩:= not_disjoint_iff.mp hh'
    have hc: 1≤(E k∩E i).card :=
      card_pos.mpr ⟨e,mem_inter.mpr ⟨hk',hi'⟩⟩
    exact le_mul_of_one_le_left (L77_m65 q (L77_m124 hn p hp) _) (by exact_mod_cast hc)
  refine h₁.trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((L77_m64 hk ht).trans (L77_m147 hn h).2.2.2.1)
    (L77_m61 _ _)).trans ?_
  rw [L77_m132 hn]
  exact L77_m131 hn (by norm_num)
lemma L77_m214
    (W:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (k:Block n) (hk: k∈tests b H) (hkw:Disjoint (E k) W)
    (S:Fam n) (hj: ∀ i∈S, i∈ordinary b H ∧ (free H i∩W).card = 1 ∧
      (free H i \ E i).card≤1 ∧ i≠k ∧ ¬ Disjoint (E i) (E k)) :
    let q:= L77_m96 p
    (∑ i∈S, allOn q (E i \ E k)) ≤ powN n (-0.9) := by
  intro q
  let D:= fun i:Block n => (i∩k).card = 2
  let T:= S.filter D
  let U:= S.filter fun i => ¬ D i
  have h₁: (∑ i∈T, allOn q (E i \ E k)) ≤ powN n (-1.4) := by
    apply L77_m213 hn h p hp W hw hd E hs k hk hkw
    intro i hi
    obtain ⟨hi,hc⟩:= mem_filter.mp hi
    obtain ⟨ho,h1,h2,_,h3⟩:= hj i hi
    exact ⟨ho,h1,h2,hc,h3⟩
  have h₂: (∑ i∈U, allOn q (E i \ E k)) ≤ powN n (-91/100) := by
    have ht (i) : E i⊆pairs i:= (hs i).trans sdiff_subset
    refine L77_m201 hn h p hp U (fun i hi => (hj i (mem_filter.mp hi).1).1)
      E (fun i hi => ⟨hs i,(hj i (mem_filter.mp hi).1).2.2.1⟩) k
      (L77_m62 hk) (E k) (ht k) ?_
    intro i hi
    obtain ⟨hi,hne⟩:= mem_filter.mp hi
    obtain ⟨ho,_,_,h1,h2⟩:= hj i hi
    obtain ⟨hl,hu⟩:= L77_m76 (L77_m63 ho).1 (L77_m62 hk) h1 (ht i) (ht k) h2
    unfold D at hne
    exact mem_Icc.mpr ⟨by omega,hu⟩
  rw [← sum_filter_add_sum_filter_not S D]
  refine (add_le_add h₁ h₂).trans ?_
  have h3:= L77_m131 hn (by norm_num: (-1.4:ℝ)≤-91/100)
  have h4:= L77_m149 hn h (a:=-91/100) (x:=2) (c:=-0.9) (by norm_num) (by norm_num)
  linarith only [h3,h4]
lemma L77_m215
    (W X:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hx:X⊆ordinary b H) (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (Z:Fam n) (hz:Z = ∅ ∨ Z = W)
    (k:Block n) (hk: k∈exceptional b H) :
    let I:= L77_m97 b H W
    let A:= I∪X
    let E:= fun i => if i∈A then free H i \ Z else free H i
    let q:= L77_m96 p
    let J:= fun i => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn q (E i∪E k) else 0
    let B:= fun i => if ¬ Disjoint (free H k) (free H i \ W) then
      allOn q (free H k∪(free H i \ W)) else 0
    (∑ i∈A, J i) ≤
      ((if ¬ Disjoint (free H k) W then allOn q (free H k)*powN n (-45/100) else 0) +
       allOn q (free H k)*powN n (-0.9)) + ∑ i∈X, B i := by
  intro I A E q J B
  have hq:= L77_m124 hn p hp
  have hz':Z⊆W:= hz.elim (fun h => h.symm ▸ Finset.empty_subset W)
    (fun h => h.symm ▸ Finset.Subset.refl W)
  obtain ⟨hs,hm,hi',_⟩:= L77_m101 W X hX Z hz'
  have ha:A⊆ordinary b H:= Finset.union_subset (filter_subset _ _) hx
  have hkA: k∉A:= fun h' => (Finset.mem_sdiff.mp (ha h')).2 hk
  have hke:E k = free H k:= if_neg hkA
  have hu: 0 ≤ allOn q (free H k):= L77_m65 q hq _
  have hb0 (i) : 0≤B i := by
    unfold B
    split
    · exact L77_m65 _ hq _
    · exact le_rfl
  let D:= ¬ Disjoint (free H k) W
  let S:= if D ∧ Z = ∅ then A else I
  have hr:S⊆ordinary b H := by
    unfold S
    split
    · exact ha
    · exact filter_subset _ _
  have hsmall (i) (hi: i∈S) : (free H i \ E i).card≤1 := by
    unfold S at hi
    split at hi
    · rename_i hz''
      have he:E i = free H i \ Z:= if_pos hi
      simp [he,hz''.2]
    · exact hm i (Finset.mem_sdiff.mpr ⟨(mem_filter.mp hi).1,(hi' i hi).1⟩)
  have hleft: (∑ i∈A, J i)≤(∑ i∈S, J i) + ∑ i∈X, B i := by
    unfold S
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun i _ => hb0 i)
    · rename_i hh
      have hdis:Disjoint I X:= Finset.disjoint_left.mpr fun i hi => (hi' i hi).1
      rw [sum_union hdis]
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i hi
      unfold J
      split
      · rename_i hj
        obtain ⟨e,h1,h2⟩:= not_disjoint_iff.mp hj.2
        rw [hke] at h1 ⊢
        have he:E i = free H i \ Z:= if_pos (mem_union_right I hi)
        have hn': e∉W := by
          intro hew
          rcases hz with hz|hz
          · exact hh ⟨not_disjoint_iff.mpr ⟨e,h1,hew⟩,hz⟩
          · rw [he,hz] at h2
            exact (Finset.mem_sdiff.mp h2).2 hew
        have hf: ¬ Disjoint (free H k) (free H i \ W) :=
          not_disjoint_iff.mpr ⟨e,h1,Finset.mem_sdiff.mpr ⟨hs i h2,hn'⟩⟩
        unfold B
        rw [if_pos hf,Finset.union_comm (E i),he]
        exact L77_m67 q hq (Finset.union_subset_union (Finset.Subset.refl _)
          (sdiff_subset_sdiff (Finset.Subset.refl _) hz'))
      · exact hb0 _
  refine hleft.trans (add_le_add ?_ le_rfl)
  have heq:= L77_m82 q E S k
  change (∑ i∈S, J i) = _ at heq
  rw [heq]
  let U:= S.filter fun i => i≠k ∧ ¬ Disjoint (E k) (E i)
  have hsub:U⊆S:= filter_subset _ _
  have htk:= (mem_filter.mp hk).1
  have hk0: 0 ≤ allOn q (E k):= L77_m65 q hq _
  by_cases hh:D
  · rw [if_pos hh]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hu (L77_m61 _ _))
    have hle:= L77_m200 hn h p hp U (hsub.trans hr)
      E (fun i hi => ⟨hs i,hsmall i (hsub hi)⟩) k (L77_m62 htk)
      (E k) ((hs k).trans sdiff_subset)
      (fun i hi => ⟨(mem_filter.mp hi).2.1,fun hd => (mem_filter.mp hi).2.2 hd.symm⟩)
    exact (mul_le_mul_of_nonneg_left hle hk0).trans (by rw [hke])
  · rw [if_neg hh,zero_add]
    have hkw:Disjoint (E k) W:= hke.symm ▸ not_not.mp hh
    have hle: (∑ i∈U, allOn q (E i \ E k)) ≤ powN n (-0.9) := by
      apply L77_m214 hn h p hp W hw hd E hs k htk hkw
      intro i hi
      have hi': i∈I:= by simpa only [S,hh,false_and,if_false] using hsub hi
      exact ⟨hr (hsub hi),(mem_filter.mp hi').2,hsmall i (hsub hi),
        (mem_filter.mp hi).2.1,fun hh => (mem_filter.mp hi).2.2 hh.symm⟩
    exact (mul_le_mul_of_nonneg_left hle hk0).trans (by rw [hke])
lemma L77_m216
    (W X:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hx:X⊆ordinary b H) (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (Z:Fam n) (hz:Z = ∅ ∨ Z = W) :
    let I:= L77_m97 b H W
    let A:= I∪X
    let E:= fun i => if i∈A then free H i \ Z else free H i
    let T:= exceptional b H
    let q:= L77_m96 p
    let J:= fun i k => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn q (E i∪E k) else 0
    let u:= fun i => allOn q (free H i)
    (∑ i∈T, u i)≤2*powN n (56/100) →
    (∑ i∈T with ¬ Disjoint (free H i) W, u i)≤4*powN n (-1/10) →
    (∑ i∈X, ∑ k∈T with ¬ Disjoint (free H k) (free H i \ W),
      allOn q (free H k∪(free H i \ W)))≤4*powN n (-1/10) →
    (∑ k∈T, ∑ i∈A, J i k) ≤ powN n (-0.3)+4*powN n (-1/10) := by
  intro I A E T q J u h₁ h₂ h₃
  refine (sum_le_sum (L77_m215 hn h p hp W X hw hd hx hX Z hz)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,
    ← sum_mul,← sum_mul,sum_comm (s:=T) (t:=X)]
  apply add_le_add
  · refine (add_le_add (mul_le_mul_of_nonneg_right h₂ (L77_m61 _ _))
      (mul_le_mul_of_nonneg_right h₁ (L77_m61 _ _))).trans ?_
    rw [mul_assoc,mul_assoc (2:ℝ),L77_m132 hn,L77_m132 hn]
    have h4:= L77_m131 hn (by norm_num: (-1/10:ℝ)+ -45/100≤-0.34)
    have h5:= L77_m131 hn (by norm_num: (56/100:ℝ)+ -0.9≤-0.34)
    have h6:= L77_m149 hn h (a:=-0.34) (c:=-0.3) (x:=6) (by norm_num) (by norm_num)
    linarith only [h4,h5,h6]
  · simp only [sum_filter] at h₃
    exact h₃
lemma L77_m217
    {i:Block n} (hi: i∈tests b H) (T:Fam n) (ht:T⊆pairs i)
    (hc: b-1≤4*T.card) :
    let q:= L77_m96 p
    allOn q T ≤ powN n (-0.48) := by
  intro q
  refine (L77_m205 hn h p hp hi T ht).2.trans ?_
  apply le_of_pow_le_pow_left₀ (by norm_num: (4:ℕ)≠0) (L77_m61 _ _)
  have hpow:= pow_le_pow_right₀ (by norm_num: 1≤(2:ℝ)) hc
  rw [mul_comm 4,pow_mul] at hpow
  unfold fair pwr
  rw [← mul_div_assoc,mul_one,div_pow]
  calc
    _≤8*(2/pwr (b-1)) := by
      unfold pwr
      rw [← mul_div_assoc,show (2:ℝ)^4 = 8*2 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _≤8*powN n (-1.99):= mul_le_mul_of_nonneg_left (L77_m161 hn h) (by norm_num)
    _≤_ := by
      rw [show (powN n (-0.48))^4 = (powN n (-0.48)*powN n (-0.48))*
        (powN n (-0.48)*powN n (-0.48)) by ring,L77_m132 hn,L77_m132 hn]
      exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m218
    (X:Fam n) (hx:X⊆ordinary b H) (F:Block n → Fam n)
    (hs: ∀ i∈X, F i⊆pairs i ∧ (F i).card = b-1)
    (hc: ∀ e:Block n, e.card = 2 → (X.filter fun i => e∈F i).card≤8)
    (hsep: ∀ i∈X, ∀ j∈X, i≠j → b-1≤4*(F i \ F j).card)
    (k:Block n) (hk: k∈X) :
    let q:= L77_m96 p
    (∑ i∈X with i≠k ∧ ¬ Disjoint (F k) (F i), allOn q (F i \ F k)) ≤
      powN n (-45/100) := by
  intro q
  let S:= X.filter fun i => i≠k ∧ ¬ Disjoint (F k) (F i)
  let B:= fun e => X.filter fun i => e∈F i
  have hsub:S⊆(F k).biUnion B := by
    intro i hi
    obtain ⟨hi,_,hh⟩:= mem_filter.mp hi
    obtain ⟨e,hk',hi'⟩:= not_disjoint_iff.mp hh
    exact mem_biUnion.mpr ⟨e,hk',mem_filter.mpr ⟨hi,hi'⟩⟩
  have hle:S.card ≤ b*8 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans
      ((sum_le_sum fun e he => hc e
        (mem_powersetCard.mp ((hs k hk).1 he)).2).trans ?_))
    rw [sum_const,smul_eq_mul,(hs k hk).2]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh (i) (hi: i∈S) : allOn q (F i \ F k) ≤ powN n (-0.48) := by
    obtain ⟨hi,hne,_⟩:= mem_filter.mp hi
    exact L77_m217 hn h p hp (Finset.mem_sdiff.mp (hx hi)).1 _
      (sdiff_subset.trans (hs i hi).1) (hsep i hi k hk hne)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h': (S.card:ℝ)≤8*powN n 0.001 := by
    rw [mul_comm]
    exact le_trans (by exact_mod_cast hle: (S.card:ℝ)≤(b:ℝ)*8)
      (mul_le_mul_of_nonneg_right (L77_m147 hn h).2.2.1 (by norm_num))
  refine (mul_le_mul_of_nonneg_right h' (L77_m61 _ _)).trans ?_
  rw [mul_assoc,L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m219
    (P Q:Fam n) (hP:Legal b H M K r P) (hQ:Q = ∅ ∨ Legal b H M K r Q)
    (W:Fam n) (hw:W = (inside P \ inside H)∪(inside Q \ inside H))
    (X:Fam n) (hx:X⊆ordinary b H)
    (hs: ∀ U∈X, ∃ uv:Block n × Fin n, U = insert uv.2 uv.1 ∧
        Disjoint (star uv.1 uv.2) W ∧
        ((uv∈stars (b-1) H P ∧ ∀ V∈Q, 4*(uv.1∩V).card≤3*(b-1)) ∨
         (uv∈stars (b-1) H Q ∧ ∀ V∈P, 4*(uv.1∩V).card≤3*(b-1)))) :
    let q:= L77_m96 p
    let F:= fun i => free H i \ W
    (X.card:ℝ)≤2*(n:ℝ)^2 ∧
    (∀ i∈X, 2≤(free H i∩W).card) ∧
    (∀ i∈X, (F i).card = b-1) ∧
    ∀ k∈X, (∑ i∈X with i≠k ∧ ¬ Disjoint (F k) (F i), allOn q (F i \ F k)) ≤
      powN n (-45/100) := by
  intro q F
  obtain ⟨hd,hd',hc⟩:= L77_m118 P hQ hP
  have hb:= L77_m140 hn h
  have hstar (i) (hi: i∈X) : ∃ A∈P∪Q, ∃ x, x∉A ∧ i = insert x A ∧
      F i = star A x ∧ A.card = b-1 ∧
      ∀ V∈P∪Q, A≠V → 4*(A∩V).card≤3*(b-1) := by
    obtain ⟨uv,he,hdis,hh⟩:= hs i hi
    have hmem (S) (hm: uv∈stars (b-1) H S) : uv.1∈S :=
      (mem_product.mp (mem_filter.mp hm).1).1
    have ht:= L77_m86 (b:=b) P Q hd hd' uv.1
      (hh.imp (fun h => ⟨hmem P h.1,h.2⟩) (fun h => ⟨hmem Q h.1,h.2⟩))
    have hh': ∃ S:Fam n, inside S \ inside H⊆W ∧ uv∈stars (b-1) H S := by
      rcases hh with hh|hh
      · exact ⟨P,by rw [hw]; exact Finset.subset_union_left,hh.1⟩
      · exact ⟨Q,by rw [hw]; exact Finset.subset_union_right,hh.1⟩
    obtain ⟨S,hsub,hst⟩:= hh'
    obtain ⟨_,ha,hx',_⟩:= mem_filter.mp hst
    refine ⟨uv.1,ht.1,uv.2,hx',he,?_,ha,ht.2⟩
    rw [he]
    exact (L77_m39 (by omega: 3 ≤ b) S W hsub hst hdis).2.1
  obtain ⟨hxc,he⟩:= L77_m84 P Q X hd hd' hc F (by
    intro i hi
    obtain ⟨A,ha,x,hx',h1,h2,_⟩:= hstar i hi
    exact ⟨A,ha,x,hx',h1,h2⟩)
  have hcard (i) (hi: i∈X) : (F i).card = b-1 := by
    obtain ⟨A,_,x,hx',_,h2,h3,_⟩:= hstar i hi
    rw [h2,(L77_m38 A x hx').1,h3]
  refine ⟨hxc,?_,hcard,?_⟩
  · intro i hi
    have h1:= L77_m74 ((show 5≤6 by norm_num).trans (L77_m140 hn h)) (hx hi)
    have h2:= card_sdiff_add_card_inter (free H i) W
    have h3: (free H i \ W).card = b-1:= hcard i hi
    omega
  · apply L77_m218 hn h p hp X hx F (fun i hi =>
      ⟨sdiff_subset.trans sdiff_subset,hcard i hi⟩) he
    intro i hi j hj hne
    obtain ⟨A,_,x,hx',h1,h2,h3,h4⟩:= hstar i hi
    obtain ⟨B,hb',z,hz,g1,g2,g3,_⟩:= hstar j hj
    rw [h2,g2]
    rw [h1,g1] at hne
    exact L77_m85 A B x z hx' hz h3 g3 hb hne (h4 B hb')
lemma L77_m220
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (U:Fam n) (hu:U⊆ordinary b H)
    (hm: ∀ i∈U, (free H i \ E i).card≤1)
    (k:Block n) (hk: k∈tests b H) :
    let q:= L77_m96 p
    (∑ i∈U with i≠k ∧ ¬ Disjoint (E k) (E i), allOn q (E i \ E k)) ≤
      powN n (-45/100) := by
  intro q
  refine L77_m200 hn h p hp _ ((filter_subset _ _).trans hu) E
    (fun i hi => ⟨hs i,hm i (mem_filter.mp hi).1⟩) k (L77_m62 hk)
    (E k) ((hs k).trans sdiff_subset) ?_
  intro i hi
  obtain ⟨_,hne,hd⟩:= mem_filter.mp hi
  exact ⟨hne,fun h' => hd h'.symm⟩
lemma L77_m221
    (W X:Fam n) (hx:X⊆ordinary b H)
    (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (Z:Fam n) (hz:Z = ∅ ∨ Z = W) :
    let I:= L77_m97 b H W
    let A:= I∪X
    let E:= fun i => if i∈A then free H i \ Z else free H i
    let q:= L77_m96 p
    let F:= fun i => free H i \ W
    let J:= fun i k => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn q (E i∪E k) else 0
    (∀ k∈X, (∑ i∈X with i≠k ∧ ¬ Disjoint (F k) (F i), allOn q (F i \ F k)) ≤
      powN n (-45/100)) →
    (∑ k∈X, allOn q (E k)) ≤ powN n 0.02 →
    (∑ k∈X, ∑ i∈A, J i k) ≤ powN n (-0.4) := by
  intro I A E q F J hstar hmass
  have hz':Z⊆W:= by rcases hz with rfl|rfl <;> simp
  obtain ⟨hs,hm,hi',hx'⟩:= L77_m101 W X hX Z hz'
  have hdis:Disjoint I X:= Finset.disjoint_left.mpr fun i hi => (hi' i hi).1
  have hrow (k) (hk: k∈X) :
      (∑ i∈A, J i k) ≤ allOn q (E k)*(2*powN n (-45/100)) := by
    have h₁:= L77_m220 hn h p hp E hs I (filter_subset _ _)
      (fun i hi => hm i (Finset.mem_sdiff.mpr ⟨(mem_filter.mp hi).1,(hi' i hi).1⟩))
      k (Finset.mem_sdiff.mp (hx hk)).1
    have h₂: (∑ i∈X with i≠k ∧ ¬ Disjoint (E k) (E i), allOn q (E i \ E k)) ≤
        powN n (-45/100) := by
      rcases hz with hz|hz
      · apply L77_m220 hn h p hp E hs X hx _ k (Finset.mem_sdiff.mp (hx hk)).1
        intro i hi
        have he:E i = free H i \ Z:= hx' i hi
        simp [he,hz]
      · refine le_trans (le_of_eq ?_) (hstar k hk)
        rw [sum_filter,sum_filter]
        apply sum_congr rfl
        intro i hi
        have he (j) (hj: j∈X) : E j = F j:= by rw [show E j = free H j \ Z from hx' j hj,hz]
        rw [he k hk,he i hi]
    have heq:= L77_m82 q E A k
    change (∑ i∈A, J i k) = _ at heq
    rw [heq,filter_union,sum_union (hdis.mono (filter_subset _ _)
      (filter_subset _ _)),two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (L77_m65 _ (L77_m124 hn p hp) _)
  refine (sum_le_sum hrow).trans ?_
  rw [← sum_mul,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass (L77_m61 _ _))
    (zero_le_two: (0:ℝ)≤2)).trans ?_
  rw [L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m222
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (R:Fam n) (hr:R⊆ordinary b H)
    (hm: ∀ i∈R, (free H i \ E i).card≤1)
    (sel:Block n → Block n → Prop)
    (hsel: ∀ i j, sel i j ↔ i∈R ∧ j∈R ∧ i≠j ∧
      (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)) :
    let q:= L77_m96 p
    let S:= tests b H
    let c:= fun i => ∑ j∈R with i≠j ∧ ¬ Disjoint (E j) (E i) ∧ ¬ sel i j,
      allOn q (E j \ E i)
    ∀ i∈S, (∑ j∈S.erase i with sel i j, allOn q (E j \ E i)) ≤ powN n (-45/100) ∧
    (∀ j, sel i j →
      (∑ k∈R with i≠k ∧ k≠j ∧ ¬ Disjoint (E k) (E i∪E j),
        allOn q (E k \ (E i∪E j))) ≤ powN n (-45/100)) ∧
    c i ≤ powN n (-45/100) ∧ (i∈R → c i ≤ powN n (-91/100)) := by
  intro q S c i hi
  have ht (i) : E i⊆pairs i:= (hs i).trans sdiff_subset
  have hij:= L77_m62 hi
  have he (j) (hj: j∈R):= And.intro (hs j) (hm j hj)
  refine ⟨?_,?_,?_,?_⟩
  · let U:= (S.erase i).filter (sel i)
    have hu:U⊆R:= fun j hj => ((hsel i j).mp (mem_filter.mp hj).2).2.1
    refine L77_m200 hn h p hp U (hu.trans hr) E (fun j hj => he j (hu hj)) i hij
      (E i) (ht i) ?_
    intro j hj
    obtain ⟨_,_,hne,_,hd⟩:= (hsel i j).mp (mem_filter.mp hj).2
    exact ⟨hne.symm,hd⟩
  · intro j hj
    obtain ⟨_,hj,_,hc,_⟩:= (hsel i j).mp hj
    refine L77_m204 hn h p hp _ ((filter_subset _ _).trans hr) E
      (fun k hk => he k (mem_filter.mp hk).1) i j hij (L77_m63 (hr hj)).1 hc
      _ (Finset.union_subset_union (ht i) (ht j)) ?_
    intro k hk
    obtain ⟨_,hne,hk'⟩:= mem_filter.mp hk
    exact ⟨hne.symm,hk'⟩
  · refine L77_m200 hn h p hp _ ((filter_subset _ _).trans hr) E
      (fun k hk => he k (mem_filter.mp hk).1) i hij _ (ht i) ?_
    intro j hj
    obtain ⟨_,hne,hh,_⟩:= mem_filter.mp hj
    exact ⟨hne.symm,hh⟩
  · intro hir
    refine L77_m201 hn h p hp _ ((filter_subset _ _).trans hr) E
      (fun k hk => he k (mem_filter.mp hk).1) i hij _ (ht i) ?_
    intro j hj
    obtain ⟨hj,hne,hh,hnot⟩:= mem_filter.mp hj
    obtain ⟨hl,hu⟩:= L77_m76 (L77_m63 (hr hj)).1 hij hne.symm (ht j) (ht i) hh
    have hc: (j∩i).card≠2 := by
      intro hc
      rw [Finset.inter_comm] at hc
      exact hnot ((hsel i j).mpr ⟨hir,hj,hne,hc,hh⟩)
    exact mem_Icc.mpr ⟨by omega,hu⟩
lemma L77_m223
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (I:Fam n) (hi:I⊆ordinary b H)
    (hm: ∀ i∈I, (free H i \ E i).card≤1)
    (hv: (∑ i∈I, fair (free H i)) ≤ powN n 0.54) :
    let q:= L77_m96 p
    (∀ i∈I, b-1≤(E i).card) ∧
    (∑ i∈I, allOn q (E i)) ≤ powN n 0.55 := by
  intro q
  constructor
  · intro i hi'
    have h1:= L77_m74 ((show 5≤6 by norm_num).trans (L77_m140 hn h)) (hi hi')
    have h2:= hm i hi'
    have h3:= card_sdiff_of_subset (hs i)
    have h4:= L77_m140 hn h
    omega
  · have h1 (i) (hi': i∈I) : allOn q (E i)≤4*fair (free H i) := by
      have hle:= (L77_m205 hn h p hp (Finset.mem_sdiff.mp (hi hi')).1
        (E i) ((hs i).trans sdiff_subset)).2
      linarith only [hle,L77_m71 (hs i) (hm i hi')]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hv (by norm_num: (0:ℝ)≤4)).trans
      (L77_m149 hn h (by norm_num) (by norm_num))
lemma L77_m224
    (R:Fam n) (hr:R⊆ordinary b H)
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (hm: ∀ i∈R, (free H i \ E i).card≤1)
    (sel:Block n → Block n → Prop)
    (hsel: ∀ i j, sel i j ↔ i∈R ∧ j∈R ∧ i≠j ∧
      (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)) :
    let q:= L77_m96 p
    let S:= tests b H
    let K:= fun i j k => if sel i j ∧ i≠k ∧ k≠j ∧ ¬ Disjoint (E k) (E i∪E j) then
      allOn q (E i∪E j∪E k) else 0
    (∑ k∈S \ R, allOn q (E k))≤3*powN n (56/100) →
    (∑ k∈S \ R, ∑ i∈S, ∑ j∈S, K i j k) ≤ powN n (-0.3) := by
  intro q S K hmass
  have hsym (i j) (hs: sel i j) : sel j i := by
    obtain ⟨hi,hj,hne,hc,hd⟩:= (hsel i j).mp hs
    rw [Finset.inter_comm] at hc
    exact (hsel j i).mpr ⟨hj,hi,hne.symm,hc,fun h => hd h.symm⟩
  have hrow (k) (hk: k∈S \ R) :
      (∑ i∈S, ∑ j∈S, K i j k)≤18*allOn q (E k)*(powN n (-45/100))^2 :=
    L77_m212 hn h p hp R hr E hs hm sel (fun i j => (hsel i j).mp)
      hsym k (Finset.mem_sdiff.mp hk).1
  refine (sum_le_sum hrow).trans ?_
  rw [← sum_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass
    (by norm_num: (0:ℝ)≤18)) (sq_nonneg _)).trans ?_
  rw [sq,← mul_assoc (18:ℝ),mul_assoc (18*3:ℝ),L77_m132 hn,L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m225
    (I X R:Fam n) (hI:I⊆R) (hX:X⊆ordinary b H) (hr:R⊆ordinary b H)
    (hdis:Disjoint I X)
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (hm: ∀ i∈R, (free H i \ E i).card≤1)
    (he: ∀ i∈I∪X, b-1≤(E i).card)
    (sel:Block n → Block n → Prop)
    (hsel: ∀ i j, sel i j ↔ i∈R ∧ j∈R ∧ i≠j ∧
      (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)) :
    let q:= L77_m96 p
    let S:= tests b H
    let A:= I∪X
    let u:= fun i => allOn q (E i)
    let J:= fun i k => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn q (E i∪E k) else 0
    let err:= fun i => L77_m88 q E (E i) (sel i) (S.erase i)
    (∑ i∈I, u i) ≤ powN n 0.55 →
    (∑ i∈X, u i) ≤ powN n 0.02 →
    (∑ k∈S \ R, u k)≤3*powN n (56/100) →
    (∑ k∈S \ R, ∑ i∈A, J i k)≤2*powN n (-0.3)+4*powN n (-1/10) →
    (∑ i∈A, err i)≤41*powN n (-1/10) := by
  intro q S A u J err hmi hmx hmn hJ
  have ha:A⊆S:= (Finset.union_subset (hI.trans hr) hX).trans sdiff_subset
  have hq:= L77_m124 hn p hp
  have hu (i) (hi: i∈A) : 0 ≤ u i ∧ u i ≤ powN n (-1.99) :=
    ⟨L77_m65 q hq _, L77_m207 hn h p hp (ha hi) _ ((hs i).trans sdiff_subset) (he i hi)⟩
  have hrow:= L77_m222 hn h p hp E hs R hr hm sel hsel
  let r:= powN n (-45/100)
  let c:= fun i => ∑ j∈R with i≠j ∧ ¬ Disjoint (E j) (E i) ∧ ¬ sel i j,
    allOn q (E j \ E i)
  have h₁: (∑ i∈A, (2*(u i)^2+10*u i*(c i+2*r^2)))≤2*powN n (-0.3) := by
    rw [sum_union hdis,two_mul (powN n (-0.3))]
    apply add_le_add
    · refine L77_m162 hn h I u c (fun i hi => hu i (mem_union_left _ hi))
        0.55 (-0.9) (by norm_num) le_rfl ?_ hmi
      intro i hi
      exact ((hrow i (ha (mem_union_left _ hi))).2.2.2 (hI hi)).trans
        (L77_m131 hn (by norm_num))
    · exact L77_m162 hn h X u c (fun i hi => hu i (mem_union_right _ hi))
        0.02 (-45/100) (by norm_num) (by norm_num)
        (fun i hi => (hrow i (ha (mem_union_right _ hi))).2.2.1) hmx
  have h₂:= L77_m224 hn h p hp R hr E hs hm sel hsel hmn
  have hh (i j) (hj: sel i j) : j∈R ∧ i≠j ∧ ¬ Disjoint (E j) (E i) := by
    obtain ⟨_,hj,hne,_,hd⟩:= (hsel i j).mp hj
    exact ⟨hj,hne,hd⟩
  refine (L77_m90 S R A ha q hq E sel r hh (fun i hi => (hrow i (ha hi)).1)
    (fun i hi => (hrow i (ha hi)).2.1)).trans ?_
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add hJ h₂)
    (by norm_num: (0:ℝ)≤10))).trans ?_
  have h₃:= L77_m149 hn h (a:=-0.3) (c:=-1/10) (x:=32) (by norm_num) (by norm_num)
  linarith only [h₃]
end
section
variable (hn: cutoff ≤ n) (h:Dense n b y)
include hn h
lemma L77_m226
    (u:Batch n b k y H M K r) (hloss:BitLoss)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
    (W A:Fam n) (G:Block n → Prop) (hA:A⊆ordinary b H)
    (hsize: ∀ U∈A, 2≤(free H U \ W).card) :
    let q:= L77_m96 p
    let S:= tests b H
    let E:= free H
    let F:= fun U => if U∈A then free H U \ W else free H U
    let sel:= L77_m103 G
    let stat:= L77_m93 A S
    let cost:= L77_m91 A S
    let d:= stat (Block n) q F (sel F)-stat (Block n) q E (sel E)
    let a:= cost (Block n) q F (sel F)+cost (Block n) q E (sel E)
    let J:= (ordinary b H \ A).filter fun U => ¬ Disjoint (free H U) W
    let v:= fun U => allOn q (free H U \ W)
    let t:= -32*powN n (-1/10)
    ratioAvoid b H W p ≤ exp (d+a) ∧
      ∀ P, Legal b H M K r P → W = inside P \ inside H →
        (∑ U∈J, v U)≤14*powN n (-1/10) → exp (d-a+t) ≤ ratioAvoid b H W p := by
  intro q S E F sel stat cost d a J v t
  let C:= fun (T:Block n → Fam n) R => ∀ i∈S, ¬ T i⊆R
  have hq: ∀ e, 0 ≤ q e ∧ q e < 1:= L77_m124 hn p hp
  have hAS:A⊆S:= fun _ hi => (Finset.mem_sdiff.mp (hA hi)).1
  have hEF: ∀ i∈S \ A, E i = F i :=
    fun i hi => (if_neg (Finset.mem_sdiff.mp hi).2).symm
  have he: ∀ i∈S, (E i).Nonempty:= fun i hi => L77_m7 u.he i hi
  have hf: ∀ i∈S, (F i).Nonempty := by
    intro i hi
    unfold F
    split
    · rename_i hm
      exact card_pos.mp (lt_of_lt_of_le (by norm_num) (hsize i hm))
    · exact he i hi
  have hu: ∀ i∈A, allOn q (E i)≤1/2 := by
    intro i hi
    have hs: free H i \ W⊆free H i:= sdiff_subset
    exact L77_m194 hn h p hp (hAS hi) (fun _ h' => h')
      ((hsize i hi).trans (card_le_card hs))
  have hv: ∀ i∈A, allOn q (F i)≤1/2 := by
    intro i hi
    unfold F
    rw [if_pos hi]
    exact L77_m194 hn h p hp (hAS hi) sdiff_subset (hsize i hi)
  have hs (T:Block n → Fam n) : ∀ i j, sel T i j ↔ sel T j i := by
    have hv': ∀ i j, sel T i j → sel T j i := by
      intro i j hs'
      obtain ⟨hne,hi,hj,hc,hd⟩:= hs'
      have hc': (j∩i).card = 2:= by rw [Finset.inter_comm]; exact hc
      exact ⟨hne.symm,hj,hi,hc',fun hdis => hd hdis.symm⟩
    exact fun i j => ⟨hv' i j,hv' j i⟩
  have h0 (T) : ∀ i, ¬ sel T i i:= fun _ h' => h'.1 rfl
  have hdis (T) : ∀ i∈A, ∀ j∈S, sel T i j → ¬ Disjoint (T j) (T i) :=
    fun _ _ _ _ h' => h'.2.2.2.2
  have hlog: |log (probBits q (C F))-log (probBits q (C E))-d| ≤ a :=
    L77_m95 hq hloss S A hAS E F hEF he hf hu hv (sel E) (sel F)
      (hs E) (h0 E) (hdis E) (hs F) (h0 F) (hdis F)
  have hden: avoidMass b H ∅ p = probBits q (C E) := by
    rw [L77_m6]
    simp [C,S,E,q]
  rw [← hden] at hlog
  have hpos: 0 < probBits q (C F) := by
    apply L77_m9 hq
    intro i hi hi'
    obtain ⟨e,he'⟩:= hf i hi
    exact notMem_empty e (hi' he')
  have hle: avoidMass b H W p ≤ probBits q (C F) := by
    rw [L77_m6]
    apply L77_m10 hq
    intro R hr i hi hsub
    apply hr i hi
    unfold F at hsub
    split at hsub
    · exact hsub
    · exact fun _ h' => hsub (Finset.mem_sdiff.mp h').1
  have hcmp:= L77_m28 (L77_m125 hn u.he p hp) hpos hle hlog
  refine ⟨hcmp.1,?_⟩
  intro P hP hW hj
  apply hcmp.2
  subst W
  exact L77_m193 hn h p hp hloss P hP.1 A hf hj
lemma L77_m227
    (P:Fam n) (p:Block n → ℝ) (hp: ∀ e, |p e-1/2|≤(L n)^6/n)
    (U:Block n) (hu:U∈ordinary b H)
    (hm: 2≤(free H U∩(inside P \ inside H)).card) :
    let q:= L77_m96 p
    let w:= powN n (9/10)
    let m:= ∑ V∈P, (U∩V).card.choose 2
    let j:= ∑ V∈P, min 2 ((U∩V).card.choose 2)
    allOn q (free H U \ (inside P \ inside H))*w^2 ≤
      (8*(2:ℝ)^(-d b))*(pwr m*w^j) := by
  intro q w m j
  have hsub: free H U∩(inside P \ inside H)⊆pairs U∩(inside P \ inside H) :=
    fun _ he => mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp (mem_inter.mp he).1).1,(mem_inter.mp he).2⟩
  have hm': 2 ≤ m:= hm.trans ((card_le_card hsub).trans (L77_m57 H P U))
  have hj: 2 ≤ j := by
    have h₁: min 2 m ≤ j:= L77_m58 P (fun V => (U∩V).card.choose 2)
    omega
  have hw: 1 ≤ w:= one_le_rpow (L77_m120 hn).le (by norm_num)
  have hf:= L77_m195 hn h p hp hu (free H U) (inside P \ inside H) (fun _ h' => h')
    (by simp) m (L77_m57 H P U)
  calc
    _≤(8*pwr m*(2:ℝ)^(-d b))*w^j :=
      mul_le_mul hf (pow_le_pow_right₀ hw hj) (sq_nonneg _) (by unfold pwr; positivity)
    _ = _:= by ring
lemma L77_m228 (hr:RegularB b y H)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
    (W X:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (Z:Fam n) (hz:Z⊆W) :
    let I:= L77_m97 b H W
    let A:= I∪X
    let E:= fun i => if i∈A then free H i \ Z else free H i
    let G:= fun i => i∈ordinary b H ∧ i∉X
    let sel:= fun i j => i≠j ∧ G i ∧ G j ∧ (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)
    let q:= L77_m96 p
    let g:= fun i j => if sel i j then (if j∈A then (1:ℝ)/2 else 1)*
      (allOn q (E j \ E i)-allOn q (E j)) else 0
    ∀ i∈I, ∀ e∈E i,
      |(∑ j∈ordinary b H with e∈free H j, if e∈E j then g i j else 0) -
        (if e∈W then (1:ℝ)/2 else 1)*theta n b| ≤ powN n (-0.94) := by
  intro I A E G sel q g i hi e he
  obtain ⟨hs,hm,hi',_⟩:= L77_m101 W X hX Z hz
  have ho:= (mem_filter.mp hi).1
  have hc:= (L77_m63 ho).1
  have ht:E i⊆pairs i:= (hs i).trans sdiff_subset
  obtain ⟨hep,hef⟩:= Finset.mem_sdiff.mp (hs i he)
  have h2:= (mem_powersetCard.mp hep).2
  have hq:= L77_m124 hn p hp
  refine L77_m176 hn h hr W hw hd h2 hef i hc _ _ (by split <;> norm_num) ?_ ?_
  · intro j hj hj'
    have hw0: 0≤16*(2:ℝ)^(-d b):= by positivity
    by_cases ha: e∈E j
    · rw [if_pos ha]
      unfold g
      split
      · rename_i hsel
        have hc':= hsel.2.2.2.1
        have hle: (pairs j∩E i).card≤1 := by
          have hh: pairs j∩E i⊆{e} := by
            intro a haa
            obtain ⟨ha',hb'⟩:= mem_inter.mp haa
            exact mem_singleton.mpr (L77_m68 hep (Finset.mem_sdiff.mp hj').1
              hc' a (ht hb') ha')
          simpa using card_le_card hh
        have hb':= L77_m195 hn h p hp hj (E j) (E i) (hs j)
          (hm j (Finset.mem_sdiff.mpr hsel.2.2.1)) 1 hle
        have hx: allOn q (E j \ E i)≤16*(2:ℝ)^(-d b) := by
          simpa only [pwr,pow_one,show (8:ℝ)*2=16 by norm_num] using hb'
        have h0: 0 ≤ allOn q (E j):= L77_m65 _ hq _
        have h1: allOn q (E j) ≤ allOn q (E j \ E i):= L77_m67 _ hq sdiff_subset
        split <;> apply abs_le.mpr <;> constructor <;> linarith only [hx,h0,h1,hw0]
      · rwa [abs_zero]
    · rwa [if_neg ha,abs_zero]
  · intro j hj hj' hgood
    have hje:= (Finset.mem_sdiff.mp hj').1
    have hc':= L77_m69 hep hje (fun a ha => hgood a (mem_union_right _ ha))
    have hne: i≠j := by
      intro hij
      rw [← hij,Finset.inter_self,hc] at hc'
      have:= L77_m140 hn h
      omega
    have hh: free H j∩W⊆{e} := by
      intro a ha
      obtain ⟨ha,ha'⟩:= mem_inter.mp ha
      exact mem_singleton.mpr
        (hgood a (mem_union_left _ ha') (Finset.mem_sdiff.mp ha).1)
    have hle: (free H j∩W).card≤1:= by simpa using card_le_card hh
    have hjx: j∉X:= fun hx => by have:= hX j hx; omega
    have hiff: j∈A ↔ e∈W := by
      constructor
      · intro hjA
        have hjI:= (mem_union.mp hjA).resolve_right hjx
        have hcj:= (mem_filter.mp hjI).2
        have hjeq:= eq_of_subset_of_card_le hh (by simp [hcj])
        exact (mem_inter.mp (show e∈free H j∩W by simp [hjeq])).2
      · intro hw'
        have hpos:= card_pos.mpr
          (show (free H j∩W).Nonempty from ⟨e,mem_inter.mpr ⟨hj',hw'⟩⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hj,by omega⟩)
    have hjE:E j = free H j := by
      unfold E
      split
      · apply sdiff_eq_self_of_disjoint
        apply Finset.disjoint_left.mpr
        intro a ha haz
        have heq:= mem_singleton.mp (hh (mem_inter.mpr ⟨ha,hz haz⟩))
        have hei: e∈free H i \ Z:= (hi' i hi).2 ▸ he
        exact (Finset.mem_sdiff.mp hei).2 (heq ▸ haz)
      · rfl
    have he': e∈E j:= by rw [hjE]; exact hj'
    have hsel: sel i j:= ⟨hne,⟨ho,(hi' i hi).1⟩,⟨hj,hjx⟩,hc',
      not_disjoint_iff.mpr ⟨e,he',he⟩⟩
    have hcard: (free H j∩E i).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨e,eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hj',he⟩,?_⟩⟩
      intro a ha
      obtain ⟨ha,ha'⟩:= mem_inter.mp ha
      exact hgood a (mem_union_right _ (ht ha')) (Finset.mem_sdiff.mp ha).1
    rw [if_pos he']
    unfold g
    rw [if_pos hsel,hjE,if_congr hiff rfl rfl,← mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by split <;> norm_num)).trans ?_
    exact L77_m206 hn h p hp (Finset.mem_sdiff.mp hj).1 (E i) hcard
lemma L77_m229 (hr:RegularB b y H)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
    (W X:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hc: (W.card:ℝ) ≤ powN n 1.01)
    (hx:X⊆ordinary b H) (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (Z:Fam n) (hz:Z⊆W) :
    let I:= L77_m97 b H W
    let A:= I∪X
    let E:= fun i => if i∈A then free H i \ Z else free H i
    let G:= fun i => i∈ordinary b H ∧ i∉X
    let sel:= fun i j => i≠j ∧ G i ∧ G j ∧ (i∩j).card = 2 ∧ ¬ Disjoint (E j) (E i)
    let q:= L77_m96 p
    let S:= tests b H
    let u:= fun i => allOn q (E i)
    let c:= fun i j => if sel i j then allOn q (E i∪E j)-u i*u j else 0
    let stat:= (∑ i∈A, (-u i + ∑ j∈S \ A, c i j))+(∑ i∈A, ∑ j∈A, c i j)/2
    let t:= fun i => ((E i).card:ℝ)-(E i∩W).card/2
    |stat+(∑ i∈X, u i)-(∑ i∈I, fair (E i)*(-1+t i*theta n b))| ≤
      powN n (-0.37) := by
  intro I A E G sel q S u c stat t
  let g:= fun i j => if sel i j then (if j∈A then (1:ℝ)/2 else 1)*
    (allOn q (E j \ E i)-allOn q (E j)) else 0
  obtain ⟨hs,hm,hi',_⟩:= L77_m101 W X hX Z hz
  have hsub:A⊆S:= (Finset.union_subset (filter_subset _ _) hx).trans
    sdiff_subset
  have hdis:Disjoint I X:= Finset.disjoint_left.mpr fun i hi => (hi' i hi).1
  have hstat: stat+(∑ i∈X, u i) = ∑ i∈I, u i*(-1+∑ j∈S, g i j) := by
    have he: stat = ∑ i∈A, u i*(-1+∑ j∈S, g i j) :=
      by convert L77_m72 A S hsub q E sel using 1 <;> congr!
    rw [he,sum_union hdis,add_assoc,← sum_add_distrib]
    have hzero (i) (hi: i∈X) : u i*(-1+∑ j∈S, g i j)+u i = 0 := by
      have h0 (j) : g i j = 0:= if_neg (fun h => h.2.1.2 hi)
      simp [h0]
    rw [sum_eq_zero hzero,add_zero]
  rw [hstat,← sum_sub_distrib]
  have hrow (i) (hi: i∈I) :
      |u i*(-1+∑ j∈S, g i j)-fair (E i)*(-1+t i*theta n b)| ≤
        (2*fair (free H i))*powN n (-0.92) := by
    have ht:= (Finset.mem_sdiff.mp (mem_filter.mp hi).1).1
    have hs':E i⊆pairs i:= (hs i).trans sdiff_subset
    have ht':= L77_m64 ht hs'
    have hg: |(∑ j∈S, g i j)-t i*theta n b| ≤ powN n (-0.93) := by
      have hh (j) (hj: g i j≠0) : j∈ordinary b H ∧ (i∩j).card = 2 ∧
          ¬ Disjoint (E j) (E i) := by
        have hj': sel i j:= Classical.byContradiction fun h => hj (if_neg h)
        exact ⟨hj'.2.2.1.1,hj'.2.2.2⟩
      rw [L77_m73 E hs i (g i) hh]
      exact L77_m159 hn h (E i) W ht' _ (L77_m228 hn h hr p hp W X hw hd hX Z hz i hi)
    have hz0: 0 ≤ t i := by
      have hh:= Nat.cast_le (α:= ℝ) |>.mpr
        (card_le_card (show E i∩W⊆E i from Finset.inter_subset_left))
      unfold t
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) (E i).card]
    have hzt: t i ≤ d b:= (sub_le_self _ (by positivity)).trans ht'
    refine (L77_m160 hn h (by unfold fair pwr; positivity)
      (L77_m65 _ (L77_m124 hn p hp) _) (L77_m205 hn h p hp ht (E i) hs').1 hg hz0 hzt).trans ?_
    exact mul_le_mul_of_nonneg_right (L77_m71 (hs i)
      (hm i (Finset.mem_sdiff.mpr ⟨(mem_filter.mp hi).1,(hi' i hi).1⟩))) (L77_m61 _ _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
  rw [← sum_mul,← mul_sum,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (L77_m177 hn h W hw hd hc).1 (L77_m61 _ _)) (zero_le_two: (0:ℝ)≤2)).trans ?_
  rw [L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
lemma L77_m230 (hr:RegularB b y H)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
    (W X:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hc: (W.card:ℝ) ≤ powN n 1.01)
    (hx:X⊆ordinary b H) (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (hxc: (X.card:ℝ)≤2*(n:ℝ)^2) :
      let I:= L77_m97 b H W
      let A:= I∪X
      let G:= fun U => U∈ordinary b H ∧ U∉X
      let q:= L77_m96 p
      let S:= tests b H
      let E:= free H
      let F:= fun U => if U∈A then free H U \ W else free H U
      let sel:= L77_m103 G
      let stat:= L77_m93 A S
      let d:= stat (Block n) q F (sel F)-stat (Block n) q E (sel E)
      let s:= ∑ U∈X, allOn q (free H U \ W)
      |d+s+(∑ a∈W, penalty b H a)| ≤ powN n (-1/10) := by
  intro I A G q S E F sel stat d s
  let R:= fun T:Fam n =>
    fair T*(-1+((T.card:ℝ)-(T∩W).card/2)*theta n b)
  let x:= ∑ i∈X, allOn q (E i)
  let r₀:= ∑ i∈I, R (free H i)
  let r₁:= ∑ i∈I, R (free H i \ W)
  have hstat (Z:Fam n) (hz:Z⊆W) :
      let T:= fun i => if i∈A then free H i \ Z else free H i
      |stat (Block n) q T (sel T)+(∑ i∈X, allOn q (free H i \ Z)) -
        (∑ i∈I, R (free H i \ Z))| ≤ powN n (-0.37) := by
    intro T
    have ht (i) (hi: i∈A) : T i = free H i \ Z:= if_pos hi
    have he: (∑ i∈I, R (free H i \ Z)) = ∑ i∈I, R (T i) :=
      sum_congr rfl fun i hi => congrArg R (ht i (mem_union_left _ hi)).symm
    have he': (∑ i∈X, allOn q (free H i \ Z)) = ∑ i∈X, allOn q (T i) :=
      sum_congr rfl fun i hi => congrArg (allOn q) (ht i (mem_union_right _ hi)).symm
    rw [he,he']
    unfold stat L77_m93
    convert L77_m229 hn h hr p hp W X hw hd hc hx hX Z hz using 1
    congr!
  have h₀: |stat (Block n) q E (sel E)+x-r₀| ≤ powN n (-0.37) := by
    have ht:= hstat ∅ (Finset.empty_subset _)
    dsimp only at ht
    simpa only [sdiff_empty,ite_self] using ht
  have h₁: |stat (Block n) q F (sel F)+s-r₁| ≤ powN n (-0.37) :=
    hstat W (Finset.Subset.refl _)
  have h₂: |r₁-r₀+(∑ a∈W, penalty b H a)| ≤ powN n (-0.37) :=
    (L77_m179 hn h hr W hw hd hc).trans (L77_m131 hn (by norm_num))
  have h₃: |x| ≤ powN n (-0.37) :=
    (L77_m208 hn h p hp X hx hxc).trans (L77_m131 hn (by norm_num))
  have h₄:= L77_m149 hn h (x:=4) (a:=-0.37) (c:=-1/10) (by norm_num) (by norm_num)
  unfold d
  apply abs_le.mpr
  constructor <;> linarith only [h₄,(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₁).1,
    (abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]
lemma L77_m231 (hr:RegularB b y H)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
    (P Q:Fam n) (hP:Legal b H M K r P) (hQ:Q = ∅ ∨ Legal b H M K r Q) :
    let W:= (inside P \ inside H)∪(inside Q \ inside H)
    let T:= exceptional b H
    let q:= L77_m96 p
    let u:= fun i => allOn q (free H i)
    (∑ i∈T, u i)≤2*powN n (56/100) ∧
      (∑ i∈T with ¬ Disjoint (free H i) W, u i)≤4*powN n (-1/10) := by
  intro W T q u
  have hq:= L77_m124 hn p hp
  have h0 (i) : 0 ≤ u i:= L77_m65 q hq _
  have h1 (Z) (hz:Z = ∅ ∨ Legal b H M K r Z) :
      (∑ i∈T with ¬ Disjoint (free H i) (inside Z \ inside H), u i)≤2*powN n (-1/10) := by
    rcases hz with rfl | hz
    · have hn':= L77_m61 n (-1/10)
      simpa [inside] using (mul_nonneg (zero_le_two: (0:ℝ)≤2) hn')
    · refine le_trans ?_ (L77_m139 hn h Z hz.1 p hp)
      exact sum_le_sum fun i _ => L77_m67 _ hq sdiff_subset
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hr.2.2 (zero_le_two: (0:ℝ)≤2))
    rw [mul_sum]
    exact sum_le_sum fun i hi => (L77_m205 hn h p hp
      (mem_filter.mp hi).1 (free H i) sdiff_subset).2
  · refine le_trans ?_ ((add_le_add (h1 P (Or.inr hP)) (h1 Q hQ)).trans (le_of_eq (by ring)))
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hh:Disjoint (free H i) (inside P \ inside H) →
        Disjoint (free H i) (inside Q \ inside H) → Disjoint (free H i) W :=
      fun a b => Finset.disjoint_union_right.mpr ⟨a,b⟩
    split_ifs <;> first | linarith only [h0 i] | tauto
lemma L77_m232
    (E:Block n → Fam n) (hs: ∀ i, E i⊆free H i)
    (X:Fam n) (hx:X⊆ordinary b H) (hc: (X.card:ℝ)≤2*(n:ℝ)^2)
    (he: ∀ i∈X, b-1≤(E i).card)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n) :
    let q:= L77_m96 p
    (∑ i∈X, allOn q (E i)) ≤ powN n 0.02 := by
  intro q
  refine (sum_le_sum fun i hi => L77_m207 hn h p hp
    (Finset.mem_sdiff.mp (hx hi)).1 (E i) ((hs i).trans sdiff_subset) (he i hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (L77_m61 _ _)).trans ?_
  rw [mul_assoc,show (n:ℝ)^2 = powN n 2 by norm_num [powN],L77_m132 hn]
  exact L77_m149 hn h (by norm_num) (by norm_num)
end
section
variable (hn: cutoff ≤ n) (h:Dense n b y)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
include hn h hp
lemma L77_m233
    (P:Fam n) (hP:Legal b H M K r P) :
    let q:= L77_m96 p
    let W:= inside P \ inside H
    let B:= (ordinary b H).filter fun U => 2≤(free H U∩W).card ∧
      ∀ V∈P, 5*(U∩V).card < 4*b
    (∑ U∈B, allOn q (free H U \ W)) ≤ powN n (-1/10) := by
  intro q W B
  let w:= powN n (9/10)
  let f:= fun U:Block n =>
    pwr (∑ V∈P, (U∩V).card.choose 2)*w^(∑ V∈P, min 2 ((U∩V).card.choose 2))
  have hcard:= L77_m112 P hP
  have hdis: disj P ∧ ∀ V∈P, V.card ≤ b := by
    obtain ⟨hd,hs,_⟩:= L77_m108 hP
    exact ⟨hd,fun V hv => (hs V hv).2.trans (by omega)⟩
  have hU: ∀ U∈B, U.card = b ∧ (∅ : Block n)⊆U ∧ ∀ V∈P, 5*(U∩V).card < 4*b := by
    intro U hu
    obtain ⟨ho,_,hh⟩:= mem_filter.mp hu
    have ht:= (Finset.mem_sdiff.mp ho).1
    exact ⟨(mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2,by simp,hh⟩
  have hsum: (∑ U∈B, f U)≤(n.choose b:ℝ)*(1+(P.card:ℝ)/n) := by
    have hh:= L77_m169 hn h P hdis.1 hcard hdis.2 ∅ (by simp) B hU
    simpa [f,w] using hh
  have h₁: (P.card:ℝ)/n≤1 :=
    (div_le_iff₀ (L77_m119 hn).1).mpr (by rw [one_mul]; exact Nat.cast_le.mpr hcard)
  have h₂: (∑ U∈B, f U)≤(n.choose b:ℝ)*2 :=
    hsum.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁]) (Nat.cast_nonneg _))
  have h₃: (∑ U∈B, allOn q (free H U \ W))*w^2 ≤ powN n (-1/10)*w^2 := by
    calc
      _≤(8*(2:ℝ)^(-d b)) * ∑ U∈B, f U := by
        rw [sum_mul,mul_sum]
        apply sum_le_sum
        intro U hu
        obtain ⟨ho,hm,_⟩:= mem_filter.mp hu
        exact L77_m227 hn h P p hp U ho hm
      _≤(8*(2:ℝ)^(-d b))*((n.choose b:ℝ)*2):= mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 16*nu n b:= by unfold nu; ring
      _≤_:= L77_m155 hn h
  by_contra! hh
  have hw: 0 < w:= rpow_pos_of_pos (L77_m119 hn).1 _
  exact (mul_lt_mul_of_pos_right hh (by positivity: 0 < w^2)).not_ge h₃
lemma L77_m234
    (W X:Fam n) (hw: ∀ a∈W, a.card = 2 ∧ a∉inside H)
    (hd: ∀ x, num W (fun a => x∈a)≤2*(b:ℝ))
    (hc: (W.card:ℝ) ≤ powN n 1.01) (hx:X⊆ordinary b H)
    (hX: ∀ j∈X, 2≤(free H j∩W).card)
    (hxc: (X.card:ℝ)≤2*(n:ℝ)^2) (hcard: ∀ i∈X, (free H i \ W).card = b-1)
    (Z:Fam n) (hz:Z = ∅ ∨ Z = W) :
      let I:= L77_m97 b H W
      let A:= I∪X
      let G:= fun U => U∈ordinary b H ∧ U∉X
      let q:= L77_m96 p
      let S:= tests b H
      let E:= fun i => if i∈A then free H i \ Z else free H i
      let sel:= L77_m103 G
      let cost:= L77_m91 A S
      (∑ i∈exceptional b H, allOn q (free H i))≤2*powN n (56/100) →
      (∑ i∈exceptional b H with ¬ Disjoint (free H i) W,
        allOn q (free H i))≤4*powN n (-1/10) →
      (∑ i∈X, ∑ k∈exceptional b H with ¬ Disjoint (free H k) (free H i \ W),
        allOn q (free H k∪(free H i \ W)))≤4*powN n (-1/10) →
      (∀ k∈X, (∑ i∈X with i≠k ∧ ¬ Disjoint (free H k \ W) (free H i \ W),
        allOn q ((free H i \ W) \ (free H k \ W))) ≤ powN n (-45/100)) →
      cost (Block n) q E (sel E)≤41*powN n (-1/10) := by
  intro I A G q S E sel cost ht₁ ht₂ hj hstar
  let R:= ordinary b H \ X
  let T:= exceptional b H
  let u:= fun i => allOn q (E i)
  let J:= fun i k => if i≠k ∧ ¬ Disjoint (E k) (E i) then allOn q (E i∪E k) else 0
  have hz':Z⊆W:= by rcases hz with rfl|rfl <;> simp
  obtain ⟨hs,hm,hi',hx'⟩:= L77_m101 W X hX Z hz'
  have hI:I⊆R:= fun i hi =>
    Finset.mem_sdiff.mpr ⟨(mem_filter.mp hi).1,(hi' i hi).1⟩
  have hdis:Disjoint I X:= Finset.disjoint_left.mpr fun i hi => (hi' i hi).1
  have hO:A⊆ordinary b H:= Finset.union_subset (filter_subset _ _) hx
  have hsel (i j) : sel E i j ↔ i∈R ∧ j∈R ∧ i≠j ∧ (i∩j).card = 2 ∧
      ¬ Disjoint (E j) (E i) := by
    simp only [sel,L77_m103,G,R,Finset.mem_sdiff]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,a,d⟩, fun ⟨a,b,c,d⟩ => ⟨c,a,b,d⟩⟩
  obtain ⟨hi₁,hi₂⟩:= L77_m223 hn h p hp E hs I (filter_subset _ _)
    (fun i hi => hm i (hI hi)) (L77_m177 hn h W hw hd hc).1
  have hx₁ (i) (hi: i∈X) : b-1≤(E i).card := by
    rw [show E i = free H i \ Z from hx' i hi,← hcard i hi]
    exact card_le_card (sdiff_subset_sdiff (Finset.Subset.refl _) hz')
  have hx₂: (∑ i∈X, u i) ≤ powN n 0.02:= L77_m232 hn h E hs X hx hxc hx₁ p hp
  have he (i) (hi: i∈A) : b-1≤(E i).card :=
    (mem_union.mp hi).elim (hi₁ i) (hx₁ i)
  obtain ⟨hnr,hdt⟩:= L77_m87 b H X hx
  have hN: (∑ k∈S \ R, u k)≤3*powN n (56/100) := by
    rw [hnr,sum_union hdt]
    have ht: (∑ k∈T, u k)≤2*powN n (56/100) := by
      refine le_trans (le_of_eq ?_) ht₁
      apply sum_congr rfl
      intro i hi
      have hna: i∉A:= fun h' => (Finset.mem_sdiff.mp (hO h')).2 hi
      exact congrArg (allOn q) (show E i = free H i from if_neg hna)
    have h':= hx₂.trans (L77_m131 hn (by norm_num: (0.02:ℝ)≤56/100))
    exact (add_le_add ht h').trans (le_of_eq (by ring))
  have hJ: (∑ k∈S \ R, ∑ i∈A, J i k)≤2*powN n (-0.3)+4*powN n (-1/10) := by
    rw [hnr,sum_union hdt]
    have h1: (∑ k∈T, ∑ i∈A, J i k) ≤ powN n (-0.3)+4*powN n (-1/10) :=
      L77_m216 hn h p hp W X hw hd hx hX Z hz ht₁ ht₂ hj
    have h2: (∑ k∈X, ∑ i∈A, J i k) ≤ powN n (-0.4) :=
      L77_m221 hn h p hp W X hx hX Z hz hstar hx₂
    exact (add_le_add h1 (h2.trans (L77_m131 hn
      (by norm_num: (-0.4:ℝ)≤-0.3)))).trans (le_of_eq (by ring))
  refine le_trans (le_of_eq (L77_m92 A S q E (sel E))) ?_
  exact L77_m225 hn h p hp I X R hI hx sdiff_subset hdis E hs hm he
    (sel E) hsel hi₂ hx₂ hN hJ
end
section
variable (hn: cutoff ≤ n) (h:Dense n b y)
include hn h
lemma L77_m235
    (u:Batch n b k y H M K r)
    (p:Block n → ℝ) (hp: ∀ a, |p a-1/2|≤(L n)^6/n)
    (P:Fam n) (hP:Legal b H M K r P) (Q:Fam n) (hQ:Q = ∅ ∨ Legal b H M K r Q)
    (W:Fam n) (hw:W = (inside P \ inside H)∪(inside Q \ inside H)) :
      let c:= b-1
      let q:= L77_m96 p
      let I:= L77_m97 b H W
      let j:= fun T:Fam n =>
        ∑ E∈exceptional b H with ¬ Disjoint (free H E) T, allOn q (free H E∪T)
      ∀ X:Fam n, (I∪X)⊆ordinary b H → (∑ U∈X, j (free H U \ W))≤4*powN n (-1/10) →
      (∀ U∈X, ∃ uv:Block n × Fin n, U = insert uv.2 uv.1 ∧
        Disjoint (star uv.1 uv.2) W ∧
        ((uv∈stars c H P ∧ ∀ V∈Q, 4*(uv.1∩V).card≤3*c) ∨
         (uv∈stars c H Q ∧ ∀ V∈P, 4*(uv.1∩V).card≤3*c))) →
      let A:= I∪X
      let G:= fun U => U∈ordinary b H ∧ U∉X
      let S:= tests b H
      let E:= free H
      let F:= fun U => if U∈A then free H U \ W else free H U
      let sel:= L77_m103 G
      let stat:= L77_m93 A S
      let cost:= L77_m91 A S
      let d:= stat (Block n) q F (sel F)-stat (Block n) q E (sel E)
      let a:= cost (Block n) q F (sel F)+cost (Block n) q E (sel E)
      let s:= ∑ U∈X, allOn q (free H U \ W)
      |d+s+(∑ a∈W, penalty b H a)| ≤ powN n (-1/10) ∧ a≤85*powN n (-1/10) := by
  intro c q I j X hx hj hs A G S E F sel stat cost d a s
  have hx':X⊆ordinary b H:= Finset.subset_union_right.trans hx
  obtain ⟨hxc,hX,hcard,hstar⟩:= L77_m219 hn h p hp P Q hP hQ W hw X hx' hs
  subst W
  obtain ⟨hw',hd,hc⟩:= L77_m158 hn h P Q hP hQ
  obtain ⟨ht₁,ht₂⟩:= L77_m231 hn h u.hg.1 p hp P Q hP hQ
  constructor
  · exact L77_m230 hn h u.hg.1 p hp _ X hw' hd hc hx' hX hxc
  have hF: cost (Block n) q F (sel F)≤41*powN n (-1/10) :=
    L77_m234 hn h p hp _ X hw' hd hc hx' hX hxc hcard _ (Or.inr rfl) ht₁ ht₂ hj hstar
  have hE: cost (Block n) q E (sel E)≤41*powN n (-1/10) := by
    have h':= L77_m234 hn h p hp _ X hw' hd hc hx' hX hxc hcard ∅
      (Or.inl rfl) ht₁ ht₂ hj hstar
    have he:E = fun i => if i∈A then free H i \ ∅ else free H i := by
      funext i
      simp [E]
    rw [he]
    exact h'
  unfold a
  exact (add_le_add hF hE).trans (by linarith only [L77_m61 n (-1/10)])
end
end
theorem L77 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (loss : BitLoss) : Forcing b H M K r := by
  intro p hp P hP W e z
  have hr := u.hg.1
  obtain ⟨X,hs,hsz,hm₁,hj,hx,hcount,hstr⟩ := L77_m153 hn h hr P hP p hp
  have hW : W = (inside P \ inside H) ∪ (inside (∅ : Fam n) \ inside H) := by
    simp [inside,W]
  have hj' := hj.trans (show 2*powN n (-1/10) ≤ 4*powN n (-1/10) by
    linarith only [L77_m61 n (-1/10)])
  obtain ⟨hd,ha⟩ := L77_m235 hn h u p hp P hP ∅ (Or.inl rfl) W hW X hs hj' hstr
  have hJ := L77_m185 hn h P hP p hp X hx hcount (L77_m233 hn h p hp P hP)
  obtain ⟨hu,hl⟩ := L77_m129 hn _ _ _ _ _ _ hd ha le_rfl hm₁
  obtain ⟨hi,lo⟩ := L77_m226 hn h u loss p hp W _ (fun i => i ∈ ordinary b H ∧ i ∉ X) hs hsz
  refine ⟨(Real.exp_le_exp.mpr hl).trans (lo P hP rfl hJ),hi.trans (Real.exp_le_exp.mpr hu),?_⟩
  intro Q hQ U
  obtain ⟨Y,hy,hsy,hm₂,hj₂,hs₂⟩ := L77_m154 hn h hr P Q hP hQ p hp
  obtain ⟨hd₂,ha₂⟩ := L77_m235 hn h u p hp P hP Q (Or.inr hQ) U rfl Y hy hj₂ hs₂
  exact (L77_m226 hn h u loss p hp U _ (fun i => i ∈ ordinary b H ∧ i ∉ Y) hy hsy).1.trans
    (Real.exp_le_exp.mpr (L77_m130 hn _ _ _ _ _ _ hd₂ ha₂ hm₂))
theorem L78_aux6 (j : ℕ) (hj : 1000000 ≤ j) (hn : 2^j ≤ n) :
    1 < (n : ℝ) ∧ 500000 ≤ Real.log n := by
  have hc : (2 : ℝ)^j ≤ n := by exact_mod_cast hn
  have hj' : (1000000 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨lt_of_lt_of_le ?_ hc, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (le_self_pow₀ (by norm_num) (by omega))
  have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hc
  rw [Real.log_pow] at hl
  linarith only [hl, mul_le_mul hj' Real.log_two_gt_d9.le (by norm_num) (Nat.cast_nonneg j)]
theorem L78_aux7 (m : ℕ) (hm0 : 10000 ≤ m) (hn : (fun j : ℕ => 2 ^ j)^[5] m ≤ n) :
    1 < (n : ℝ) ∧ 500000 ≤ Real.log n := by
  let f : ℕ → ℕ := fun j => 2 ^ j
  have hinc : id ≤ f := fun j => (show j < 2^j from Nat.lt_two_pow_self).le
  have hm : 1000000 ≤ f^[4] m := by
    rw [Function.iterate_succ_apply]
    calc
      1000000 ≤ 2 ^ 20 := by norm_num
      _ ≤ f m := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
      _ ≤ _ := Function.id_le_iterate_of_id_le hinc 3 (f m)
  rw [Function.iterate_succ_apply'] at hn
  exact L78_aux6 _ hm hn
theorem L78_aux8 (hn : cutoff ≤ n) :
    1 < (n : ℝ) ∧ 500000 ≤ Real.log n :=
  L78_aux7 10000 le_rfl hn
theorem L78_aux9 (hn : cutoff ≤ n) :
    1000000000 ≤ powN n (1/1000) ∧ Real.log n ≤ 1000 * powN n (1/1000) := by
  obtain ⟨hn1,hl⟩ := L78_aux8 hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hx : 0 < powN n (1/1000) := Real.rpow_pos_of_pos hn0 _
  have he : Real.log (powN n (1/1000)) = 1/1000 * Real.log n := Real.log_rpow hn0 _
  constructor
  · refine le_trans (by norm_num : (1000000000 : ℝ) ≤ 2 ^ 30) ?_
    rw [← Real.log_le_log_iff (by positivity) hx, Real.log_pow, he]
    norm_num only [Nat.cast_ofNat]
    linarith only [hl, Real.log_two_lt_d9]
  · linarith only [Real.log_le_self hx.le, he]
theorem L78_aux10 (hn : cutoff ≤ n) :
    1 / (100000 * powN n (1/1000)) ≤ eps n := by
  obtain ⟨hx,hl⟩ := L78_aux9 hn
  have hp : 0 < Real.log n := Real.log_pos (L78_aux8 hn).1
  unfold eps err
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
  have he : 1 / (100000 * powN n (1/1000)) * 100 = 1 / (1000 * powN n (1/1000)) := by
    ring
  rw [he]
  exact le_min (one_div_le_one_div_of_le (by norm_num) (by linarith only [hx]))
    (one_div_le_one_div_of_le hp hl)
theorem L78_aux11 (hn : cutoff ≤ n) (s : ℝ) : 0 < powN n s :=
  Real.rpow_pos_of_pos (by linarith only [(L78_aux8 hn).1]) _
theorem L78_aux12 (hn : cutoff ≤ n) {s t : ℝ} (hst : s ≤ t) :
    powN n s ≤ powN n t :=
  Real.rpow_le_rpow_of_exponent_le (L78_aux8 hn).1.le hst
theorem L78_aux13 (hn : cutoff ≤ n) (s t : ℝ) :
    powN n s * powN n t = powN n (s+t) :=
  (Real.rpow_add (by linarith only [(L78_aux8 hn).1] : (0 : ℝ) < n) _ _).symm
theorem L78_aux14 (hn : cutoff ≤ n) {s t a : ℝ}
    (ha : a ≤ 1000000000) (hst : 1/1000+s ≤ t) :
    a * powN n s ≤ powN n t := by
  calc
    _ ≤ powN n (1/1000) * powN n s :=
      mul_le_mul_of_nonneg_right (ha.trans (L78_aux9 hn).1) (L78_aux11 hn _).le
    _ = _ := L78_aux13 hn _ _
    _ ≤ _ := L78_aux12 hn hst
theorem L78_aux15 (hn : cutoff ≤ n) :
    1 ≤ L n ∧ Real.log n ≤ powN n (2/1000) ∧ L n ≤ powN n (2/1000) := by
  have h2 : 1/2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h2' : 0 < Real.log 2 := by linarith only [h2]
  have hh := (L78_aux9 hn).2
  unfold L
  refine ⟨(le_div_iff₀ h2').mpr ?_, hh.trans (L78_aux14 hn (by norm_num) (by norm_num)), ?_⟩
  · linarith only [(L78_aux8 hn).2, Real.log_two_lt_d9]
  · apply le_trans _ (L78_aux14 hn (s := 1/1000) (a := 2000) (by norm_num) (by norm_num))
    rw [div_le_iff₀ h2']
    linarith only [hh,mul_le_mul_of_nonneg_left h2.le (L78_aux11 hn (1/1000)).le]
theorem L78_aux16 (hn : cutoff ≤ n) (h : Dense n b y) :
    (b : ℝ) ≤ 2 * L n + 3 ∧ (b : ℝ) ≤ powN n (3/1000) := by
  obtain ⟨hl,_,hl'⟩ := L78_aux15 hn
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hh := (abs_le.mp h.1).2
  unfold g at hh
  have hu : (b : ℝ) ≤ 2*L n + 3 := by
    linarith only [hh,div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Real.log_nonneg hl)) h2.le]
  exact ⟨hu,(show (b : ℝ) ≤ 5*powN n (2/1000) by linarith only [hl,hl',hu]).trans
    (L78_aux14 hn (by norm_num) (by norm_num))⟩
theorem L78_aux17 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r) :
    0 ≤ edgesIn (b-1) r ∧ edgesIn (b-1) r ≤ powN n (1003/1000) ∧
      (r (b-1) : ℝ) ≤ (n : ℝ) := by
  have hm := u.prof.1.2.1
  obtain ⟨_,hmn,hk,_,hlo,_⟩ := u.params
  have hb : 1 ≤ b-1 := by
    by_contra! hh
    have hh' : b-1 = 0 := by omega
    rw [hh', Nat.cast_zero] at hlo
    linarith only [hlo, show (0 : ℝ) ≤ M / (K : ℝ) by positivity]
  have he : ∑ i ∈ Finset.Icc 1 (b-1), (i : ℝ) * (r i : ℝ) = M := by exact_mod_cast hm
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (Nat.cast_nonneg _)), ?_, ?_⟩
  · calc
      edgesIn (b-1) r ≤ ∑ i ∈ Finset.Icc 1 (b-1), (i : ℝ) * (r i : ℝ) * b := by
        apply Finset.sum_le_sum
        intro i hi
        have hib : i ≤ b := by have := (Finset.mem_Icc.mp hi).2; omega
        have hdi : d i ≤ (i : ℝ) * b := by
          unfold d
          rw [Nat.cast_choose_two]
          have hi0 := Nat.cast_nonneg (α := ℝ) i
          nlinarith only [hi0, show (i : ℝ) ≤ b by exact_mod_cast hib]
        exact (mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg _)).trans_eq (by ring)
      _ = (M : ℝ) * b := by rw [← Finset.sum_mul, he]
      _ ≤ powN n 1 * powN n (3/1000) := by
        apply mul_le_mul _ (L78_aux16 hn h).2 (by positivity) (L78_aux11 hn 1).le
        rw [powN, Real.rpow_one]
        exact_mod_cast hmn
      _ = _ := by rw [L78_aux13 hn]; norm_num
  · have hu := Finset.single_le_sum (f := fun i => i * r i) (fun i _ => Nat.zero_le _)
      (show b-1 ∈ Finset.Icc 1 (b-1) from Finset.mem_Icc.mpr ⟨hb,le_rfl⟩)
    rw [hm] at hu
    exact Nat.cast_le.mpr (by nlinarith only [hb, hu, hmn, Nat.zero_le (r (b-1))])
theorem L78_aux18 (hn : cutoff ≤ n) (u : Batch n b k y H M K r) :
    0 < d M ∧ powN n 2 ≤ 10 * d M := by
  have hmn : 85 * (n : ℝ) ≤ 100 * (M : ℝ) := by exact_mod_cast u.params.1
  have hl : (1000000000 : ℝ) ≤ n := by
    have hc := (L78_aux9 hn).1.trans (L78_aux12 hn (t := 1) (by norm_num))
    rwa [powN,Real.rpow_one] at hc
  have hp : (1 : ℝ) ≤ M := by linarith only [hmn,hl]
  unfold d powN
  rw [Nat.cast_choose_two,Real.rpow_two]
  constructor
  · exact div_pos (mul_pos (by linarith only [hp]) (by linarith only [hmn,hl])) (by norm_num)
  · have h1 : (n : ℝ)/2 ≤ M - 1 := by linarith only [hmn,hl]
    nlinarith only [mul_le_mul (h1.trans (by linarith : (M:ℝ)-1 ≤ M)) h1
      (by positivity) (by positivity), sq_nonneg (n : ℝ)]
theorem L78_aux19 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r) :
    edgesIn (b-1) r / d M ≤ powN n (-996/1000) := by
  obtain ⟨hd,hd'⟩ := L78_aux18 hn u
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 10)
  calc
    _ ≤ 10 * powN n (1003/1000) :=
        mul_le_mul_of_nonneg_left (L78_aux17 hn h u).2.1 (by norm_num)
    _ ≤ powN n (-996/1000) * powN n 2 := by
      rw [L78_aux13 hn]
      exact L78_aux14 hn (by norm_num) (by norm_num)
    _ ≤ powN n (-996/1000) * (10 * d M) :=
      mul_le_mul_of_nonneg_left hd' (L78_aux11 hn _).le
    _ = _ := by ring
theorem L78_aux20 (hn : cutoff ≤ n) (h : Dense n b y) :
    powN n (1995/1000) ≤ pwr (b-1) := by
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hn0 : (0:ℝ) < n := by linarith only [(L78_aux8 hn).1]
  obtain ⟨hl,_,hl'⟩ := L78_aux15 hn
  have hl0 : 0 < L n := by linarith only [hl]
  have hlog := Real.log_le_log hl0 hl'
  rw [powN,Real.log_rpow hn0] at hlog
  have hb : (b : ℝ) ≤ ((b-1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show b ≤ b-1+1 by omega)
  have hx := (abs_le.mp h.1).1
  unfold g at hx
  have he := mul_le_mul_of_nonneg_right hx h2.le
  have hL : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ h2.ne'
  unfold pwr powN
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hn0, Real.log_pow]
  have hd := div_mul_cancel₀ (2 * Real.log (L n)) h2.ne'
  linarith only [mul_le_mul_of_nonneg_right hb h2.le,he,hL,hlog,hd,
    Real.log_two_lt_d9,(L78_aux8 hn).2]
theorem L78_aux21 {c : ℕ} : nu n (c+1) * pwr c ≤ nu n c * n := by
  have he : d (c+1) = d c + c := by
    unfold d
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,add_comm]
  have hh : (n.choose (c+1) : ℝ) ≤ (n.choose c : ℝ) * n := by
    rw [← Nat.cast_mul,Nat.cast_le]
    calc
      _ ≤ n.choose (c+1) * (c+1) := by nlinarith [Nat.zero_le (n.choose (c+1) * c)]
      _ = _ := Nat.choose_succ_right_eq n c
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold nu pwr
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    he,show -(d c + (c:ℝ)) + c = -d c by ring,mul_right_comm (n.choose c : ℝ)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)
theorem L78_aux22 {c : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hc : a * n ≤ ((M+1-c : ℕ) : ℝ)) :
    nu n c * a ^ c ≤ nu M c := by
  have h1 : (n.descFactorial c : ℝ) ≤ (n : ℝ) ^ c := by
    exact_mod_cast Nat.descFactorial_le_pow n c
  have h2 : ((M+1-c : ℕ) : ℝ)^c ≤ (M.descFactorial c : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial M c
  have he : (n.choose c : ℝ) * a^c ≤ M.choose c := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos c) :
      (0:ℝ) < c.factorial)
    rw [← mul_assoc,← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ (n : ℝ)^c * a^c := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (a * n)^c := by rw [mul_pow,mul_comm]
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hc _).trans h2
  unfold nu
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)
theorem L78_aux23 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) :
    powN n (-lam y - 6/1000) ≤ (1-pad y-1/1000) ^ (b-1) := by
  let a := 1-pad y-1/1000
  have ha : 85/100 ≤ a := by unfold a; linarith only [hm.2.1]
  have hp : a ≤ 1 := by unfold a pad; linarith only [hm.1]
  have ha0 : 0 < a := by linarith only [ha]
  have hp0 : 0 < 1-pad y := by linarith only [hm.2.1]
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hn0 : (0:ℝ) < n := by linarith only [(L78_aux8 hn).1]
  have hd : Real.log (1-pad y) - Real.log a ≤ 1/800 := by
    rw [← Real.log_div hp0.ne' ha0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp0 ha0)).trans ?_
    have hh : (1-pad y) / a ≤ 1 + 1/800 := by
      rw [div_le_iff₀ ha0]
      unfold a at ha ⊢
      linarith only [ha]
    linarith only [hh]
  have hl : -1 ≤ Real.log a := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 1) ha0)
    rw [Real.log_div one_ne_zero ha0.ne', Real.log_one] at hh
    have hd' : 1 / a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith only [ha])
    linarith only [hh,hd']
  have hh : -(lam y) * Real.log 2 - 1/400 ≤ 2 * Real.log a := by
    linarith only [hd,(div_lt_iff₀ h2).mp hm.2.2.1]
  have hL : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ h2.ne'
  have hL' : 0 ≤ L n := by linarith only [(L78_aux15 hn).1]
  have hL'' : L n ≤ 2 * Real.log n := by
    linarith only [hL,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hL',hL']
  have hb : ((b-1 : ℕ) : ℝ) ≤ 2 * L n + 3 :=
    (Nat.cast_le.mpr (by omega : b-1 ≤ b)).trans (L78_aux16 hn h).1
  change powN n _ ≤ a ^ (b-1)
  rw [powN, ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hn0,Real.log_pow]
  have hl' := mul_le_mul_of_nonpos_right hb (Real.log_nonpos ha0.le hp)
  have hb' := mul_le_mul_of_nonneg_left hh hL'
  linarith only [hl',hb',hl,hL'',congrArg (fun z => lam y * z) hL,(L78_aux8 hn).2]
theorem L78_aux24 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) : powN n (1995/1000+y+(-lam y-6/1000)) ≤ nu M (b-1) := by
  obtain ⟨P,hP⟩ := u.ne
  simp only [retained,chosen,packs,Finset.mem_filter] at hP
  have hcard := hP.2.1
  have hsize := hP.1.1.2.2
  unfold leftV at hcard
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hcard
  have hu : (unionV P).card ≤ n := by simpa using Finset.card_le_univ (unionV P)
  have hc : (n : ℝ) - (unionV P).card = M := by
    rw [← Nat.cast_sub hu, hcard]
  have hb : 1000 * (b : ℝ) ≤ n := by
    have h' := (mul_le_mul_of_nonneg_left (L78_aux16 hn h).2
      (by norm_num : (0:ℝ) ≤ 1000)).trans (L78_aux14 hn (t := 1) (by norm_num) (by norm_num))
    rwa [powN,Real.rpow_one] at h'
  have hb' : ((b-1 : ℕ) : ℝ) ≤ b := Nat.cast_le.mpr (by omega)
  have hcm : b-1 ≤ M+1 := by
    have hmn : 85 * (n : ℝ) ≤ 100 * (M : ℝ) := by exact_mod_cast u.params.1
    have he : ((b-1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
      linarith only [hb',hb,hmn, Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast he
  have ha : 0 ≤ 1-pad y-1/1000 := by linarith only [hm.2.1]
  have hsh : (1-pad y-1/1000) * n ≤ ((M+1-(b-1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hcm,Nat.cast_add,Nat.cast_one]
    linarith only [hc,hsize,hb',hb]
  have hb1 : b-1+1 = b := by
    have hx := u.params.2.2.2.2.1
    by_contra! hn'
    have he : b-1 = 0 := by omega
    rw [he,Nat.cast_zero] at hx
    linarith only [hx,show (0:ℝ) ≤ M / (K:ℝ) by positivity]
  have hbase : powN n (1995/1000+y) ≤ nu n (b-1) := by
    apply le_of_mul_le_mul_right _ (by linarith only [(L78_aux8 hn).1] : (0:ℝ) < n)
    have hstep := L78_aux21 (n := n) (c := b-1)
    rw [hb1, h.2.1] at hstep
    calc
      _ = powN n (1+y) * powN n (1995/1000) := by
        rw [← Real.rpow_one (n : ℝ)]
        change powN n _ * powN n 1 = _
        rw [L78_aux13 hn,L78_aux13 hn]
        congr 1
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (L78_aux20 hn h) (L78_aux11 hn _).le).trans hstep
  calc
    _ ≤ powN n (1995/1000+y) * powN n (-lam y - 6/1000) := by
      rw [L78_aux13 hn]
    _ ≤ nu n (b-1) * (1-pad y-1/1000) ^ (b-1) :=
      mul_le_mul hbase (L78_aux23 hn h hm) (L78_aux11 hn _).le ((L78_aux11 hn _).le.trans hbase)
    _ ≤ _ := L78_aux22 ha hsh
theorem L78_aux25 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) : powN n (1812/1000) ≤ nu M (b-1) :=
  (L78_aux12 hn (by linarith only [hm.2.2.2.1])).trans (L78_aux24 hn h hm u)
theorem L78_aux26 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    let f := edgesIn (b-1) r
    f^2 / (2*d M) ≤ powN n (189/1000) ∧
    (r (b-1) : ℝ)^2/(2*nu M (b-1)) ≤ powN n (189/1000) ∧
    (r (b-1) : ℝ)*n/pwr (b-1) ≤ powN n (189/1000) := by
  obtain ⟨hf,hf',hr⟩ := L78_aux17 hn h u
  have hd := (L78_aux18 hn u).1
  have hv := L78_aux25 hn h hm u
  have hp := L78_aux20 hn h
  have he : (n : ℝ)^2 = powN n 2 := (Real.rpow_two _).symm
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ edgesIn (b-1) r / d M * edgesIn (b-1) r := by
        rw [div_mul_eq_mul_div,← sq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith only [hd])
      _ ≤ powN n (-996/1000) * powN n (1003/1000) :=
        mul_le_mul (L78_aux19 hn h u) hf' hf (L78_aux11 hn _).le
      _ ≤ _ := by rw [L78_aux13 hn]; exact L78_aux12 hn (by norm_num)
  · have hv0 := (L78_aux11 hn _).trans_le hv
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*nu M (b-1))]
    calc
      _ ≤ (n : ℝ)^2 := pow_le_pow_left₀ (by positivity) hr _
      _ ≤ powN n (189/1000) * powN n (1812/1000) := by
        rw [he,L78_aux13 hn]
        exact L78_aux12 hn (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hv,hv0]) (L78_aux11 hn _).le
  · rw [div_le_iff₀ ((L78_aux11 hn _).trans_le hp)]
    calc
      _ ≤ (n : ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ powN n (189/1000) * powN n (1995/1000) := by
        rw [he,L78_aux13 hn]
        exact L78_aux12 hn (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (L78_aux11 hn _).le
theorem L79_aux4 (b : ℕ) (H P : Fam n) : 0 ≤ partWeight b H P := by
  unfold partWeight
  split
  · apply Finset.prod_nonneg
    intro a _
    split <;> positivity
  exact le_rfl
theorem L79_aux5 {i : Item n} (hi : i ∈ (denseTrial b k y H M K r).C) :
    i.1 ∈ retained b k y H M K ∧ (leftV i.1).card = M ∧
      i.2 ∈ shapes (leftV i.1) K (b-1) r ∧ admB b H i.2 := by
  change i ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hi
  simp only [tokens, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hh := hi.1
  simp only [retained, Finset.mem_filter] at hh
  exact ⟨hi.1, hh.2.1, hi.2⟩
theorem L82_aux1 {c : ℕ} {P : Fam n} {R U : Block n}
    (hp : P ∈ shapes R K c r) (hu : U ∈ P) : U ⊆ R ∧ 1 ≤ U.card ∧ U.card ≤ c := by
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨⟨_,he,_,hs⟩,_⟩ := hp
  refine ⟨?_,hs _ hu⟩
  rw [← he]
  exact fun v hv => Finset.mem_biUnion.mpr ⟨U,hu,hv⟩
theorem L82_aux2 {R U : Block n} {P : Fam n} (hu : U ⊆ R)
    (hmem : U ∉ P) :
    (disj (insert U P) ∧ unionV (insert U P) = R) ↔
    (disj P ∧ unionV P = R \ U) := by
  have hne (A : Block n) (ha : A ∈ P) : U ≠ A := by
    rintro rfl
    exact hmem ha
  have he : unionV (insert U P) = U ∪ unionV P := by
    simp only [unionV,Finset.biUnion_insert,id_eq]
  rw [he]
  constructor
  · rintro ⟨hd,hs⟩
    have hd' : disj P :=
      fun _ ha _ hb h => hd (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) h
    refine ⟨hd', ?_⟩
    ext v
    constructor
    · intro hv
      refine Finset.mem_sdiff.mpr ⟨hs ▸ Finset.mem_union.mpr (Or.inr hv),?_⟩
      obtain ⟨A,hA,hvA⟩ := Finset.mem_biUnion.mp hv
      intro hvU
      exact Finset.disjoint_left.mp
        (hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hA) (hne A hA)) hvU hvA
    · intro hv
      obtain ⟨hv,hvU⟩ := Finset.mem_sdiff.mp hv
      rw [← hs] at hv
      exact (Finset.mem_union.mp hv).resolve_left hvU
  · rintro ⟨hd,hs⟩
    have hout (A : Block n) (ha : A ∈ P) : Disjoint U A := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      have h : v ∈ unionV P := Finset.mem_biUnion.mpr ⟨A,ha,hv'⟩
      rw [hs] at h
      exact (Finset.mem_sdiff.mp h).2 hv
    refine ⟨?_,by rw [hs,Finset.union_sdiff_of_subset hu]⟩
    intro A hA B hB hne
    rcases Finset.mem_insert.mp hA with rfl|ha <;> rcases Finset.mem_insert.mp hB with rfl|hb
    · contradiction
    · exact hout _ hb
    · exact (hout _ ha).symm
    · exact hd ha hb hne
theorem L82_aux3 {c j : ℕ} {R U : Block n} {P : Fam n}
    (hj : j ∈ Finset.Icc 1 c) (hu : U ∈ R.powersetCard j) (hmem : U ∉ P)
    {s : Profile} (hr : ∀ i, r i = s i + if i = j then 1 else 0) :
    insert U P ∈ shapes R (K+1) c r ↔ P ∈ shapes (R \ U) K c s := by
  obtain ⟨hu,hU⟩ := Finset.mem_powersetCard.mp hu
  have hsize : 1 ≤ U.card ∧ U.card ≤ c := hU.symm ▸ Finset.mem_Icc.mp hj
  have hcnt (i : ℕ) : ((insert U P).filter fun V => V.card = i).card =
      (P.filter fun V => V.card = i).card + if i = j then 1 else 0 := by
    rw [Finset.filter_insert]
    by_cases hi : i = j
    · rw [if_pos (hU.trans hi.symm), if_pos hi, Finset.card_insert_of_notMem]
      exact fun h => hmem (Finset.mem_filter.mp h).1
    rw [if_neg (by omega : U.card ≠ i), if_neg hi, add_zero]
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_insert_of_notMem hmem,
    Nat.add_right_cancel_iff,hcnt,hr]
  have hd := L82_aux2 hu hmem
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩
    obtain ⟨h1',h2'⟩ := hd.mp ⟨h1,h2⟩
    exact ⟨⟨h1',h2',h3,fun V hv => h4 V (Finset.mem_insert_of_mem hv)⟩,h5⟩
  · rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩
    obtain ⟨h1',h2'⟩ := hd.mpr ⟨h1,h2⟩
    refine ⟨⟨h1',h2',h3,?_⟩,h5⟩
    intro V hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hsize
    exact h4 _ hv
theorem L82_aux4 {c j : ℕ} {R U : Block n} (hj : j ∈ Finset.Icc 1 c)
    (hu : U ∈ R.powersetCard j) {s : Profile}
    (hr : ∀ i, r i = s i + if i = j then 1 else 0) :
    ((shapes R (K+1) c r).filter fun P => U ∈ P).card = (shapes (R \ U) K c s).card := by
  have hnot (P : Fam n) (hp : P ∈ shapes (R \ U) K c s) : U ∉ P := by
    intro h
    obtain ⟨hs,hc,_⟩ := L82_aux1 hp h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hc
    exact (Finset.mem_sdiff.mp (hs hv)).2 hv
  refine Finset.card_bij' (fun P _ => P.erase U) (fun P _ => insert U P) ?_ ?_ ?_ ?_
  · intro P hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    exact (L82_aux3 hj hu (Finset.notMem_erase _ _) hr).mp (by rwa [Finset.insert_erase hm])
  · intro P hp
    exact Finset.mem_filter.mpr ⟨(L82_aux3 hj hu (hnot P hp) hr).mpr hp,Finset.mem_insert_self U P⟩
  · intro P hp
    exact Finset.insert_erase (Finset.mem_filter.mp hp).2
  intro P hp
  exact Finset.erase_insert (hnot P hp)
theorem L82_aux5 {c j : ℕ} (R : Block n) (K : ℕ) (hj : j ∈ Finset.Icc 1 c)
    {s : Profile} (hr : ∀ i, r i = s i + if i = j then 1 else 0) :
    (shapes R (K+1) c r).card * r j =
      ∑ U ∈ R.powersetCard j, (shapes (R \ U) K c s).card := by
  let D := shapes R (K+1) c r
  have hf (P : Fam n) (hp : P ∈ D) :
      ∑ U ∈ R.powersetCard j, (if U ∈ P then 1 else 0 : ℕ) = r j := by
    have he : ((R.powersetCard j).filter fun U => U ∈ P) = P.filter fun U => U.card = j := by
      ext U
      simp only [Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(L82_aux1 hp h.1).1,h.2⟩,h.1⟩⟩
    simp only [D,shapes,Finset.mem_filter] at hp
    rw [← Finset.sum_filter, he]
    simp [hp.2 j hj]
  calc
    _ = ∑ _P ∈ D, r j := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ P ∈ D, ∑ U ∈ R.powersetCard j, (if U ∈ P then 1 else 0 : ℕ) :=
        Finset.sum_congr rfl fun P hp => (hf P hp).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U hu
      rw [← Finset.sum_filter, ← L82_aux4 hj hu hr]
      simp [D]
theorem L82_aux6 {c j : ℕ} (hj : j ∈ Finset.Icc 1 c)
    {s : Profile} (hr : ∀ i, r i = s i + if i = j then 1 else 0) :
    (∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i * (r i).factorial) =
      r j * j.factorial * (∏ i ∈ Finset.Icc 1 c, i.factorial ^ s i * (s i).factorial) := by
  let F := fun i : ℕ => i.factorial ^ s i * (s i).factorial
  calc
    _ = ∏ i ∈ Finset.Icc 1 c, (if i = j then r j * j.factorial else 1) * F i := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i = j
      · subst i
        rw [if_pos rfl,hr j,if_pos rfl,pow_succ,Nat.factorial_succ]
        unfold F
        ring
      rw [hr i,if_neg h,if_neg h,add_zero,one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos hj]
theorem L82_aux7 {c : ℕ} (R : Block n) (K : ℕ) (r : Profile)
    (hk : ∑ i ∈ Finset.Icc 1 c, r i = K)
    (hm : ∑ i ∈ Finset.Icc 1 c, i * r i = R.card) :
    (shapes R K c r).card *
      (∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i * (r i).factorial) = R.card.factorial := by
  induction K generalizing R r with
  | zero =>
    have hz : ∀ i ∈ Finset.Icc 1 c, r i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (r i))).mp hk
    have he : R = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [← hm]
      exact Finset.sum_eq_zero fun i hi => by rw [hz i hi,mul_zero]
    have hd : (∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i * (r i).factorial) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hz i hi]
    have hc : shapes R 0 c r = {∅} := by
      ext P
      simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · exact fun h => Finset.card_eq_zero.mp h.1.2.2.1
      rintro rfl
      refine ⟨⟨by simp [disj],by simp [unionV,he],by simp,by simp⟩,?_⟩
      intro i hi
      simp [hz i hi]
    rw [hc,he,hd]
    simp
  | succ K ih =>
    obtain ⟨j,hj,hjr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
      ∑ i ∈ Finset.Icc 1 c, r i ≠ 0 by rw [hk]; exact Nat.succ_ne_zero K)
    let s : Profile := fun i => if i = j then r i - 1 else r i
    have hr (i : ℕ) : r i = s i + if i = j then 1 else 0 := by
      unfold s
      split
      · subst i
        omega
      · omega
    have hs : (∑ i ∈ Finset.Icc 1 c, s i) = K := by
      simp only [hr,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hj] at hk
      omega
    have hw : (∑ i ∈ Finset.Icc 1 c, i * s i) + j = R.card := by
      simp only [hr,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
        if_pos hj] at hm
      exact hm
    have hjR : j ≤ R.card := by omega
    let D := ∏ i ∈ Finset.Icc 1 c, i.factorial ^ s i * (s i).factorial
    have hi (U : Block n) (hu : U ∈ R.powersetCard j) :
        (shapes (R \ U) K c s).card * D = (R.card - j).factorial := by
      obtain ⟨hu,he⟩ := Finset.mem_powersetCard.mp hu
      have hcard : (R \ U).card = R.card - j := by rw [Finset.card_sdiff_of_subset hu,he]
      rw [← hcard]
      exact ih _ _ hs (by omega)
    rw [L82_aux6 hj hr]
    calc
      _ = ((shapes R (K+1) c r).card * r j * D) * j.factorial := by unfold D; ring
      _ = ((∑ _U ∈ R.powersetCard j, (R.card-j).factorial)) * j.factorial := by
        rw [L82_aux5 R K hj hr, Finset.sum_mul, Finset.sum_congr rfl hi]
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_powersetCard,mul_right_comm,
          Nat.choose_mul_factorial_mul_factorial hjR]
theorem L82_aux8 (u : Batch n b k y H M K r) {R : Block n} (hR : R.card = M) :
    ((shapes R K (b-1) r).card : ℝ) = multiplicity M (b-1) r := by
  have he := L82_aux7 R K r u.prof.1.1 (u.prof.1.2.1.trans hR.symm)
  rw [hR] at he
  have hd : 0 < ∏ i ∈ Finset.Icc 1 (b-1), (i.factorial : ℝ) ^ r i * (r i).factorial := by
    apply Finset.prod_pos
    intro i hi
    exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  unfold multiplicity
  apply (eq_div_iff hd.ne').mpr
  exact_mod_cast he
theorem L82_aux9 (M c : ℕ) (r : Profile) : 0 < multiplicity M c r := by
  apply div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
  apply Finset.prod_pos
  intro i hi
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))
theorem L82_aux10 (hn : cutoff ≤ n) :
    (L n)^8 ≤ powN n (1/5) ∧ Real.log n ≤ powN n (1/5) ∧
    Real.exp (-powN n (1/5)) ≤ eps n := by
  obtain ⟨hl,hl',hl''⟩ := L78_aux15 hn
  refine ⟨?_,hl'.trans (L78_aux12 hn (by norm_num)),?_⟩
  · refine (pow_le_pow_left₀ (by linarith only [hl]) hl'' _).trans ?_
    have hp : (0:ℝ) ≤ n := by positivity
    unfold powN
    rw [← Real.rpow_mul_natCast hp]
    exact Real.rpow_le_rpow_of_exponent_le (L78_aux8 hn).1.le (by norm_num)
  · rw [Real.exp_neg,← one_div]
    refine le_trans (one_div_le_one_div_of_le ?_ ?_) (L78_aux10 hn)
    · exact mul_pos (by norm_num) (L78_aux11 hn _)
    · exact le_trans (L78_aux14 hn (t := 1/5) (by norm_num) (by norm_num))
        (le_trans (by linarith) (Real.add_one_le_exp _))
theorem L82_aux11 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    (denseTrial b k y H M K r).loss * (denseTrial b k y H M K r).cap ≤
      eps n * (denseTrial b k y H M K r).norm := by
  let D := retained b k y H M K
  let Z := multiplicity M (b-1) r
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr u.ne)
  have hz : 0 < Z := L82_aux9 M (b-1) r
  obtain ⟨h1,h2,h3⟩ := L78_aux26 hn h hm u
  obtain ⟨h4,h5,h6⟩ := L82_aux10 hn
  have h7 : powN n (1/10) ≤ powN n (1/5) := L78_aux12 hn (by norm_num)
  have h8 : 12 * powN n (1/5) ≤ bigT n := L78_aux14 hn (by norm_num) (by norm_num)
  have h0 : powN n (189/1000) ≤ powN n (1/5) := L78_aux12 hn (by norm_num)
  have h9 := (abs_le.mp u.prof.2).1
  have hs := u.score
  have hp : 0 < (denseTrial b k y H M K r).norm := mul_pos (mul_pos hd hz) (Real.exp_pos _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 hp.le)
  simp only [denseTrial] at hp ⊢
  rw [← Real.exp_add,← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (Real.exp_pos _) hp),
    Real.log_exp,Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp,
    Real.log_mul (mul_pos hd hz).ne' (Real.exp_pos _).ne',Real.log_mul hd.ne' hz.ne',Real.log_exp]
  linarith only [hs,h0,h1,h2,h3,h4,h5,h7,h8,h9]
theorem L82_aux12 (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) (F : Item n → ℝ) :
    (∑ i ∈ tokens D K c r ok, F i) =
      ∑ P ∈ D, ∑ Q ∈ shapes (leftV P) K c r, if ok Q then F (P,Q) else 0 := by
  unfold tokens
  rw [Finset.sum_filter,← Finset.univ_product_univ,Finset.sum_product]
  calc
    _ = ∑ P ∈ D, ∑ Q : Fam n,
        if P ∈ D ∧ Q ∈ shapes (leftV P) K c r ∧ ok Q then F (P,Q) else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro P _ hP
      simp [hP]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P hP
      let S := shapes (leftV P) K c r
      have he : S = Finset.univ.filter (fun Q => Q ∈ S) := by ext; simp
      change _ = ∑ Q ∈ S, _
      conv_rhs => lhs; rw [he]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Q _
      by_cases hm : Q ∈ S <;> simp [hP, show (Q ∈ shapes (leftV P) K c r) = (Q ∈ S) from rfl, hm]
theorem L82_aux13 (u : Batch n b k y H M K r) (ha : Normal b H M K r)
    (hw : Admitted b H M K r) {R : Block n} (hR : R.card = M) (a : ℝ) (ha0 : 0 ≤ a) :
    let z := normalizer b H K r R
    let B := ∑ Q ∈ shapes R K (b-1) r,
      if admB b H Q then a * partWeight b H Q / z else 0
    (1-eps n) * (multiplicity M (b-1) r * a) ≤ B ∧ B ≤ multiplicity M (b-1) r * a := by
  let D := shapes R K (b-1) r
  let z := normalizer b H K r R
  let w := fun Q => if admB b H Q then partWeight b H Q else 0
  have hc : (D.card : ℝ) = multiplicity M (b-1) r := L82_aux8 u hR
  have hc0 : 0 < (D.card : ℝ) := hc.symm ▸ L82_aux9 M (b-1) r
  have hz : 0 < z := (ha R hR).1
  have hu : av D w ≤ z := by
    apply div_le_div_of_nonneg_right _ hc0.le
    apply Finset.sum_le_sum
    intro Q _
    unfold w
    split
    · exact le_rfl
    exact L79_aux4 _ _ _
  have hl : (1-eps n)*z ≤ av D w := hw R hR
  have he : (∑ Q ∈ D, if admB b H Q then a * partWeight b H Q / z else 0) =
      a * (∑ Q ∈ D, w Q) / z := by
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro Q _
    unfold w
    split <;> simp
  dsimp only
  rw [he,← hc,le_div_iff₀ hz, div_le_iff₀ hz]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hc0).mp hl) ha0],
    by linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hc0).mp hu) ha0]⟩
theorem L82_aux14 (u : Batch n b k y H M K r) (ha : Normal b H M K r)
    (hw : Admitted b H M K r) (a : ℝ) (ha0 : 0 ≤ a) :
    let D := retained b k y H M K
    let m := (D.card : ℝ) * multiplicity M (b-1) r * a
    let s := ∑ i ∈ tokens D K (b-1) r (admB b H),
      a * partWeight b H i.2 / normalizer b H K r (leftV i.1)
    (1-eps n) * m ≤ s ∧ s ≤ m := by
  let D := retained b k y H M K
  have hR (P : Fam n) (hp : P ∈ D) : (leftV P).card = M := by
    simp only [D,retained,Finset.mem_filter] at hp
    exact hp.2.1
  have hs := Finset.sum_le_sum (s := D) (fun P hp => (L82_aux13 u ha hw (hR P hp) a ha0).1)
  have ht := Finset.sum_le_sum (s := D) (fun P hp => (L82_aux13 u ha hw (hR P hp) a ha0).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hs ht
  dsimp only
  rw [L82_aux12]
  exact ⟨le_trans (le_of_eq (by unfold D; ring)) hs,le_trans ht (le_of_eq (by unfold D; ring))⟩
theorem L82 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (ha : Normal b H M K r) (hw : Admitted b H M K r) :
    (denseTrial b k y H M K r).ScaleOK := by
  have hd : (0 : ℝ) < (retained b k y H M K).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr u.ne)
  refine ⟨mul_pos (mul_pos hd (L82_aux9 M (b-1) r)) (Real.exp_pos _),
    (Real.exp_pos _).le, (Real.exp_pos _).le, L82_aux11 hn h hm u, ?_,
    L82_aux14 u ha hw _ (Real.exp_pos _).le⟩
  intro i hi
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (L79_aux4 _ _ _))
    (ha _ (L79_aux5 hi).2.1).1.le

open OMA.R_erdos_1156_R3 (packingScore eligibleProfiles trialData)
open OMA.R_erdos_1156_R3_H4_R1 (controlledProfiles)

set_option maxHeartbeats 5000000 in
lemma eligible_iff {p : ℝ} (hp : p = pad y) :
    (M,K,r) ∈ (eligibleProfiles n b k y p H).exists.choose ↔
      Batch n b k y H M K r ∧ bitTilt b H ∧ BitLoss ∧ Catalog n := by
  subst p
  rw [(eligibleProfiles n b k y (pad y) H).exists.choose_spec]
  constructor
  · rintro ⟨a,b',c,d',e,f,g',rest⟩
    exact ⟨⟨a,b',c,d',e,f,g'⟩,rest⟩
  · rintro ⟨u,rest⟩
    exact ⟨u.hk,u.he,u.hg,u.ne,u.params,u.score,u.prof,rest⟩

set_option maxHeartbeats 5000000 in
lemma data_eq {p : ℝ} (hp : p = pad y) :
    (trialData n b k y p H M K r).exists.choose =
      (let t := denseTrial b k y H M K r
       ((t.C,t.term,t.raw,t.norm), (t.near,t.farCost,t.nearCost),
          (t.loss,t.cap), fibers b H)) := by
  subst p
  exact (trialData n b k y (pad y) H M K r).exists.choose_spec

set_option maxHeartbeats 5000000 in
lemma controlled_iff :
    (M,K,r) ∈ (controlledProfiles n b H).exists.choose ↔
      Normal b H M K r ∧ Forcing b H M K r := by
  rewrite [(controlledProfiles n b H).exists.choose_spec]
  rfl

end
end OMA.S_erdos_1156

open OMA.S_erdos_1156

open OMA.R_erdos_1156_R3 (packingScore eligibleProfiles trialData)
open OMA.R_erdos_1156_R3_H4_R1 (controlledProfiles)

set_option maxHeartbeats 7000000 in
theorem OMA.solution : OMA.R_erdos_1156_R3_H4_R1.H1 := by
  intro n b y hn h1 h2 h3 h4 p
  have h : Dense n b y := ⟨h1,h2,h3,h4⟩
  have hp : p = pad y := by
    unfold p pad rho row
    split_ifs <;> rfl
  intro k H M K r hmem
  obtain ⟨u,ht,loss,cat⟩ := (eligible_iff hp).mp hmem
  have hm := L52 h
  rw [data_eq hp]
  have ha := L74 hn h u ht
  have hw := L76 hn h u ha (L75 hn h hm u ha)
  have hf := L77 hn h hm u loss
  exact ⟨controlled_iff.mpr ⟨ha,hf⟩, L82 hn h hm u ha hw⟩
