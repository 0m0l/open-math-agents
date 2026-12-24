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
theorem L7 {α : Type} (s : Finset α) (P : α → Prop) :
    num s P = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [num]
theorem L11 (n : ℕ) : 0 ≤ err n := by
  have hh : 0 ≤ Real.log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold err
  exact le_min (by norm_num) (by positivity)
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
def Trial.Far (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, ¬ T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤
      (1+eps n) * (T.raw i * T.raw j * T.farCost i j)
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
def Normal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    let a := normalizer b H K r R
    0 < a ∧ edgesIn (b-1) r / d M * (∑ e ∈ pairs R, bias b H e) - powN n (7/100)
      ≤ Real.log a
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
set_option maxHeartbeats 800000 in
theorem L80_m1 {α : Type} [DecidableEq α] (p : α → ℝ) (a : α)
    (s : Finset α) (ha : a ∉ s) (z : Finset α → ℝ) :
    let w := fun R : Finset α => ∏ i ∈ insert a s, if i ∈ R then p i else 1-p i
    (∑ R ∈ (insert a s).powerset, w R * (if a ∈ R then z R else 0)) =
      p a * ∑ R ∈ (insert a s).powerset, w R * z (insert a R) := by
  intro w
  rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro R hR
  have h : a ∉ R := fun h' => ha (Finset.mem_powerset.mp hR h')
  have he :
      (∏ i ∈ s, if i ∈ insert a R then p i else 1-p i) =
        ∏ i ∈ s, if i ∈ R then p i else 1-p i := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := by rintro rfl; contradiction
    simp [hia]
  dsimp only [w]
  rw [Finset.prod_insert ha, Finset.prod_insert ha, he]
  simp only [if_neg h, Finset.mem_insert_self, if_true]
  simp
  ring
theorem L80_m2 {α : Type} [DecidableEq α] (p : α → ℝ) (s W : Finset α)
    (hw : W ⊆ s) (z : Finset α → ℝ) :
    let w := fun R : Finset α => ∏ i ∈ s, if i ∈ R then p i else 1-p i
    (∑ R ∈ s.powerset, w R * (if W ⊆ R then z R else 0)) =
      (∏ i ∈ W, p i) * ∑ R ∈ s.powerset, w R * z (R ∪ W) := by
  intro w
  induction W using Finset.induction_on generalizing z with
  | empty => simp
  | @insert a W ha ih =>
    obtain ⟨has, hW⟩ := Finset.insert_subset_iff.mp hw
    have hs : (∑ R ∈ s.powerset, w R * (if a ∈ R then
        (if W ⊆ R then z R else 0) else 0)) =
        p a * ∑ R ∈ s.powerset, w R * (if W ⊆ insert a R then z (insert a R) else 0) := by
      have hh := L80_m1 p a (s.erase a) (Finset.notMem_erase a s)
        (fun R => if W ⊆ R then z R else 0)
      rw [Finset.insert_erase has] at hh
      exact hh
    have hsub (R : Finset α) : W ⊆ insert a R ↔ W ⊆ R := by
      constructor
      · intro h i hi
        rcases Finset.mem_insert.mp (h hi) with rfl | h'
        · contradiction
        · exact h'
      · intro h i hi
        exact Finset.mem_insert.mpr (.inr (h hi))
    simp only [hsub] at hs
    rw [ih hW (fun R => z (insert a R))] at hs
    rw [Finset.prod_insert ha, mul_assoc]
    simp only [Finset.insert_subset_iff, ite_and, Finset.union_insert]
    exact hs
theorem L80_m3 (G : Graph n) (x y : Fin n) :
    indep G {x,y} ↔ ¬ G.Adj x y := by
  constructor
  · exact fun h => h x (by simp) y (by simp)
  · intro h i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact G.irrefl
    · exact h
    · exact fun h' => h h'.symm
    · exact G.irrefl
theorem L80_m4 (G : Graph n) (U : Block n) :
    indep G U ↔ pairs U ⊆ absent G Finset.univ := by
  constructor
  · intro h e he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,
      fun x hx y hy => h x (hs hx) y (hs hy)⟩
  · intro h x hx y hy
    by_cases hxy : x = y
    · subst y; exact G.irrefl
    have hp : ({x,y} : Block n) ∈ pairs U :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨hx,Finset.singleton_subset_iff.mpr hy⟩, Finset.card_pair hxy⟩
    exact (L80_m3 G x y).mp (Finset.mem_filter.mp (h hp)).2
theorem L80_m5 (G : Graph n) (P : Fam n) :
    proper G P ↔ inside P ⊆ absent G Finset.univ := by
  constructor
  · intro h e he
    obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp he
    exact (L80_m4 G U).mp (h U hU) hu
  · intro h U hU
    exact (L80_m4 G U).mpr fun _ he => h (Finset.mem_biUnion.mpr ⟨U,hU,he⟩)
theorem L80_m6 (P : Fam n) : inside P ⊆ pairs (Finset.univ : Block n) := by
  intro e he
  obtain ⟨U,_,hu⟩ := Finset.mem_biUnion.mp he
  exact Finset.powersetCard_mono (Finset.subset_univ U) hu
theorem L80_m7 (p : Block n → ℝ) (z : Fam n → ℝ) :
    (∑ G ∈ allG n, likelihood p G * z (absent G Finset.univ)) =
      ∑ R ∈ (pairs (Finset.univ : Block n)).powerset,
        (∏ i ∈ pairs (Finset.univ : Block n), if i ∈ R then p i else 1-p i) * z R := by
  refine Finset.sum_bij (fun G _ => absent G Finset.univ) ?_ ?_ ?_ ?_
  · exact fun G _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro G _ G' _ h
    apply SimpleGraph.ext
    funext x y
    apply propext
    by_cases hxy : x = y
    · subst y; simp
    have hp : ({x,y} : Block n) ∈ pairs (Finset.univ : Block n) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
    have he := Finset.ext_iff.mp h ({x,y} : Block n)
    simp only [absent, Finset.mem_filter, hp, true_and, L80_m3, not_iff_not] at he
    exact he
  · intro R hR
    let G := SimpleGraph.fromRel (fun x y : Fin n => ({x,y} : Block n) ∉ R)
    refine ⟨G, Finset.mem_univ _, ?_⟩
    ext e
    by_cases he : e ∈ pairs (Finset.univ : Block n)
    · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
      simp only [absent, Finset.mem_filter, he, true_and, L80_m3, G,
        SimpleGraph.fromRel_adj, Finset.pair_comm y x, or_self]
      tauto
    · have h' : e ∉ R := fun h' => he (Finset.mem_powerset.mp hR h')
      simp [absent,he,h']
  · intro G _
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp only [absent, Finset.mem_filter, hi, true_and]
theorem L80_m8 (p : Block n → ℝ) (W : Fam n)
    (hw : W ⊆ pairs (Finset.univ : Block n)) (z : Fam n → ℝ) :
    (∑ G ∈ allG n, likelihood p G * (if W ⊆ absent G Finset.univ
      then z (absent G Finset.univ) else 0)) =
    (∏ i ∈ W, p i) * ∑ G ∈ allG n, likelihood p G * z (absent G Finset.univ ∪ W) := by
  rw [L80_m7 p (fun R => if W ⊆ R then z R else 0), L80_m7 p (fun R => z (R ∪ W))]
  exact L80_m2 p _ _ hw z
theorem L80_m9 (he : (fibers b H).Nonempty) (G : Graph n) :
    G ∈ fibers b H ↔ inside H ⊆ absent G Finset.univ ∧
      ∀ U ∈ tests b H, ¬free H U ⊆ absent G Finset.univ := by
  have hsize : ∀ U ∈ H, U.card = b := by
    obtain ⟨G₀,hG₀⟩ := he
    have h' : family b G₀ = H := by
      simpa only [fibers, fiber, Finset.mem_filter, Finset.mem_univ, true_and] using hG₀
    rw [← h']
    exact fun U hU => (Finset.mem_filter.mp hU).2.1
  simp only [fibers, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg
    have hF : inside H ⊆ absent G Finset.univ := by
      apply (L80_m5 G H).mp
      rw [← hg]
      exact fun U hU => (Finset.mem_filter.mp hU).2.2
    refine ⟨hF, ?_⟩
    intro U hu hsub
    obtain ⟨hs,hno⟩ := Finset.mem_sdiff.mp hu
    apply hno
    rw [← hg]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hs).2,
      (L80_m4 G U).mpr ?_⟩
    intro e he'
    by_cases hf : e ∈ inside H
    · exact hF hf
    · exact hsub (Finset.mem_sdiff.mpr ⟨he',hf⟩)
  · rintro ⟨hF,hC⟩
    ext U
    constructor
    · intro hu
      obtain ⟨hc,hi⟩ := (Finset.mem_filter.mp hu).2
      by_contra hn
      exact hC U (Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,hn⟩)
        (fun _ he' => (L80_m4 G U).mp hi (Finset.mem_sdiff.mp he').1)
    · intro hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsize U hu, (L80_m5 G H).mpr hF U hu⟩
theorem L80_m10 (he : (fibers b H).Nonempty) (p : Block n → ℝ)
    (W : Fam n) (hw : W ⊆ pairs (Finset.univ : Block n)) (hd : Disjoint W (inside H))
    (z : Fam n → ℝ) :
    (∑ G ∈ fibers b H with W ⊆ absent G Finset.univ,
        likelihood p G * z (absent G Finset.univ ∪ inside H)) =
      ((∏ e ∈ inside H, p e) * ∏ e ∈ W, p e) *
      ∑ G ∈ allG n with (∀ U ∈ tests b H, ¬free H U ⊆ (absent G Finset.univ ∪ W)),
        likelihood p G * z (absent G Finset.univ ∪ W ∪ inside H) := by
  let C := fun R : Fam n => ∀ U ∈ tests b H, ¬free H U ⊆ R
  have hC (R : Fam n) : C (R ∪ inside H) ↔ C R := by
    constructor
    · exact fun h U hu hs => h U hu fun _ h' => Finset.mem_union.mpr (.inl (hs h'))
    · intro h U hu hs
      apply h U hu
      intro e h'
      exact (Finset.mem_union.mp (hs h')).resolve_right (Finset.mem_sdiff.mp h').2
  have hs := L80_m8 p (W ∪ inside H) (Finset.union_subset hw (L80_m6 H))
    (fun R => if C R then z (R ∪ inside H) else 0)
  rw [Finset.prod_union hd, mul_comm (∏ e ∈ W, p e)] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · have hset : {G ∈ fibers b H | W ⊆ absent G Finset.univ} =
        {G ∈ allG n | W ∪ inside H ⊆ absent G Finset.univ ∧ C (absent G Finset.univ)} := by
      ext G
      have hUnion (R : Fam n) : W ∪ inside H ⊆ R ↔ W ⊆ R ∧ inside H ⊆ R := by
        refine ⟨fun h => ⟨?_,?_⟩, fun h => Finset.union_subset h.1 h.2⟩
        · exact fun _ ha => h (Finset.mem_union.mpr (.inl ha))
        · exact fun _ ha => h (Finset.mem_union.mpr (.inr ha))
      simp only [Finset.mem_filter, L80_m9 he, allG, Finset.mem_univ, true_and, C,
        hUnion]
      tauto
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro G _
    by_cases h : W ∪ inside H ⊆ absent G Finset.univ <;>
      by_cases h' : C (absent G Finset.univ) <;> simp [h,h']
  · rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro G _
    simp only [← Finset.union_assoc, hC]
    simp only [Finset.union_assoc, Finset.union_idempotent, C, mul_ite, mul_zero]
theorem L80_m11 (he : (fibers b H).Nonempty) (p : Block n → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) : 0 < avoidMass b H ∅ p := by
  apply Finset.sum_pos
  · intro G _
    apply Finset.prod_pos
    intro e _
    split
    · exact (hp e).1
    · exact sub_pos.mpr (hp e).2
  · obtain ⟨G,hG⟩ := he
    refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [Finset.union_empty] using ((L80_m9 (b := b) (H := H) ⟨G,hG⟩ G).mp hG).2
theorem L80_m12 (he : (fibers b H).Nonempty) (p : Block n → ℝ) :
    (∑ G ∈ fibers b H, likelihood p G) =
      (∏ e ∈ inside H, p e) * avoidMass b H ∅ p := by
  have h := L80_m10 he p ∅ (Finset.empty_subset _) (by simp) (fun _ => 1)
  simpa [avoidMass] using h
theorem L80_m13 (h : Block n → ℝ) (G : Graph n) :
    likelihood (fun i => Real.exp (h i) / (1 + Real.exp (h i))) G *
        (∏ i ∈ pairs (Finset.univ : Block n), (1 + Real.exp (h i))) =
      Real.exp (∑ i ∈ pairs (Finset.univ : Block n), if indep G i then h i else 0) := by
  unfold likelihood
  rw [← Finset.prod_mul_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hh : 1 + Real.exp (h i) ≠ 0 := by positivity
  by_cases hi : indep G i
  · simp only [hi, if_true, div_mul_cancel₀ _ hh]
  · simp only [hi, if_false, Real.exp_zero, sub_mul, div_mul_cancel₀ _ hh]
    ring
theorem L80_m14 (x : ℝ) :
    0 < Real.exp x / (1 + Real.exp x) ∧ Real.exp x / (1 + Real.exp x) < 1 ∧
    Real.exp x / (1 + Real.exp x) ≤ Real.exp (-Real.log 2 + x/2) := by
  have hp : 0 < 1 + Real.exp x := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hp).mpr (by linarith), ?_⟩
  rw [div_le_iff₀ hp, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hh : Real.exp x = Real.exp (x/2) * Real.exp (x/2) := by
    rw [← Real.exp_add, add_halves]
  rw [hh]
  nlinarith only [mul_nonneg (Real.exp_pos (x/2)).le (sq_nonneg (Real.exp (x/2) - 1))]
theorem L80_m15 (h : Block n → ℝ) (W : Fam n) :
    (∏ i ∈ W, Real.exp (h i) / (1 + Real.exp (h i))) ≤
       Real.exp (-(W.card : ℝ) * Real.log 2 + (∑ i ∈ W, h i)/2) := by
  calc
    _ ≤ ∏ i ∈ W, Real.exp (-Real.log 2 + h i/2) :=
      Finset.prod_le_prod (fun i _ => (L80_m14 (h i)).1.le)
        (fun i _ => (L80_m14 (h i)).2.2)
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_div]
      congr 1
      ring
theorem L80_m16 (he : (fibers b H).Nonempty) (h : Block n → ℝ)
    (W : Fam n) (hw : W ⊆ pairs (Finset.univ : Block n)) (hd : Disjoint W (inside H))
    (z : Fam n → ℝ) (u : ℝ)
    (hz : let p := fun i => Real.exp (h i) / (1 + Real.exp (h i))
          (∑ G ∈ allG n with (∀ U ∈ tests b H, ¬free H U ⊆ (absent G Finset.univ ∪ W)),
             likelihood p G * z (absent G Finset.univ ∪ W ∪ inside H)) ≤
             Real.exp u * avoidMass b H ∅ p) :
    let t := fun G : Graph n =>
      Real.exp (∑ i ∈ pairs (Finset.univ : Block n), if indep G i then h i else 0)
    av (fibers b H) (fun G => if W ⊆ absent G Finset.univ
        then t G * z (absent G Finset.univ) else 0) ≤
      Real.exp (-(W.card : ℝ) * Real.log 2 + (∑ i ∈ W, h i)/2 + u) *
        av (fibers b H) t := by
  intro t
  let p := fun i => Real.exp (h i) / (1 + Real.exp (h i))
  let d₀ := ∏ i ∈ pairs (Finset.univ : Block n), (1 + Real.exp (h i))
  have hd₀ : 0 ≤ d₀ := Finset.prod_nonneg fun _ _ => by positivity
  have hp (i) : 0 < p i ∧ p i < 1 := ⟨(L80_m14 (h i)).1, (L80_m14 (h i)).2.1⟩
  have hF : 0 ≤ ∏ e ∈ inside H, p e := Finset.prod_nonneg fun _ _ => (hp _).1.le
  have hW : 0 ≤ ∏ e ∈ W, p e := Finset.prod_nonneg fun _ _ => (hp _).1.le
  have hA := (L80_m11 he p hp).le
  let v := -(W.card : ℝ) * Real.log 2 + (∑ i ∈ W, h i)/2
  have hw' : (∏ e ∈ W, p e) ≤ Real.exp v := L80_m15 h W
  have hmain : (∑ G ∈ fibers b H with W ⊆ absent G Finset.univ,
          likelihood p G * z (absent G Finset.univ ∪ inside H)) ≤
        Real.exp (v + u) * ∑ G ∈ fibers b H, likelihood p G := by
    rw [L80_m10 he p W hw hd z, L80_m12 he p, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left hz (mul_nonneg hF hW)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hF)
      (mul_nonneg (Real.exp_pos u).le hA)).trans ?_
    exact le_of_eq (by ring)
  have ht (G : Graph n) : t G = likelihood p G * d₀ := (L80_m13 h G).symm
  unfold av
  rw [← mul_div_assoc, ← Finset.sum_filter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = (∑ G ∈ fibers b H with W ⊆ absent G Finset.univ,
          likelihood p G * z (absent G Finset.univ ∪ inside H)) * d₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro G hG
      have hg := ((L80_m9 he G).mp (Finset.mem_filter.mp hG).1).1
      rw [Finset.union_eq_left.mpr hg, ht]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hmain hd₀).trans ?_
      simp only [ht, ← Finset.sum_mul, mul_assoc, v]
      exact le_rfl
theorem L80_m17 {P : Fam n} {R : Block n} {c : ℕ} (hp : P ∈ shapes R K c r) :
    disj P ∧ inside P ⊆ pairs R ∧ ((inside P).card : ℝ) = edgesIn c r := by
  simp only [shapes, bins, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hb,hcounts⟩ := hp
  obtain ⟨hd,hu,_,hs⟩ := hb
  have hsub (U : Block n) (hU : U ∈ P) : U ⊆ R := by
    rw [← hu]
    exact fun _ h' => Finset.mem_biUnion.mpr ⟨U,hU,h'⟩
  refine ⟨hd, ?_, ?_⟩
  · intro e he
    obtain ⟨U,hU,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.powersetCard_mono (hsub U hU) he
  have hd' : (P : Set (Block n)).PairwiseDisjoint pairs := by
    intro U hU V hV huv
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨he,hc⟩ := Finset.mem_powersetCard.mp h₁
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp (hd hU hV huv) (he hx)
      ((Finset.mem_powersetCard.mp h₂).1 hx)
  unfold inside edgesIn
  rw [Finset.card_biUnion hd', Nat.cast_sum]
  have hm : ∀ U ∈ P, U.card ∈ Finset.Icc 1 c :=
    fun U hU => Finset.mem_Icc.mpr (hs U hU)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun U : Block n => U.card) hm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [← hcounts j hj, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro U hU
  rw [pairs, Finset.card_powersetCard, (Finset.mem_filter.mp hU).2, d]
theorem L80_m18 {P Q : Fam n} {c : ℕ} (hc : 2 ≤ c) (hp : disj P) (hq : disj Q) :
    bigJ c P Q ≤ Ipair P Q := by
  unfold bigJ num Ipair
  apply Nat.cast_le.mpr
  let D := @Finset.filter _ (fun uv : Block n × Block n => 3*c < 4*(uv.1 ∩ uv.2).card)
    (fun _ => Classical.propDecidable _) (P ×ˢ Q)
  have hmem (uv : Block n × Block n) (hu : uv ∈ D) :
      (uv.1 ∈ P ∧ uv.2 ∈ Q) ∧ 3*c < 4*(uv.1 ∩ uv.2).card := by
    simpa only [D, Finset.mem_filter, Finset.mem_product] using hu
  have he : ∀ uv ∈ D, ∃ e ∈ pairs uv.1, e ∈ pairs uv.2 := by
    intro uv hu
    have h := (hmem uv hu).2
    have hs : 2 ≤ (uv.1 ∩ uv.2).card := by omega
    obtain ⟨e,he⟩ := Finset.powersetCard_nonempty.mpr hs
    exact ⟨e, Finset.powersetCard_mono Finset.inter_subset_left he,
      Finset.powersetCard_mono Finset.inter_subset_right he⟩
  choose! f hf hg using he
  have uniq {A : Fam n} (ha : disj A) {u v : Block n} (hu : u ∈ A) (hv : v ∈ A)
      {e : Block n} (h₁ : e ∈ pairs u) (h₂ : e ∈ pairs v) : u = v := by
    obtain ⟨hs,hc'⟩ := Finset.mem_powersetCard.mp h₁
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    by_contra h'
    exact Finset.disjoint_left.mp (ha hu hv h') (hs hx)
      ((Finset.mem_powersetCard.mp h₂).1 hx)
  apply Finset.card_le_card_of_injOn f
  · intro uv huv
    obtain ⟨hu,hv⟩ := (hmem uv huv).1
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hu,hf _ huv⟩,
      Finset.mem_biUnion.mpr ⟨_,hv,hg _ huv⟩⟩
  · intro u hu v hv huv
    obtain ⟨hu₁,hu₂⟩ := (hmem u hu).1
    obtain ⟨hv₁,hv₂⟩ := (hmem v hv).1
    exact Prod.ext (uniq hp hu₁ hv₁ (hf _ hu) (huv.symm ▸ hf _ hv))
      (uniq hq hu₂ hv₂ (hg _ hu) (huv.symm ▸ hg _ hv))
theorem L80_m19 {P : Fam n} (b : ℕ) (H : Fam n) (hc : capOK H P) :
    partWeight b H P = Real.exp
      (((inside P ∩ inside H).card : ℝ) * Real.log 2 -
        ∑ e ∈ inside P \ inside H, penalty b H e) := by
  rw [partWeight, if_pos hc, Finset.prod_ite, Finset.prod_const]
  have he : {e ∈ inside P | e ∈ inside H} = inside P ∩ inside H := by
    ext; simp
  have he' : {e ∈ inside P | e ∉ inside H} = inside P \ inside H := by
    ext; simp
  rw [he, he', ← Real.exp_sum, Finset.sum_neg_distrib, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_neg, div_eq_mul_inv]
theorem L80_m20 (X Y F R : Fam n) (hx : X ⊆ R) :
    (X.card : ℝ) + ((Y ∩ R).card : ℝ) -
        ((X ∩ F).card : ℝ) - ((Y ∩ F).card : ℝ) - ((X ∩ Y).card : ℝ) ≤
      ((((X \ F ∪ Y \ F) ∩ R).card) : ℝ) := by
  have hy : ((Y ∩ R) ∩ F).card ≤ (Y ∩ F).card := by
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_inter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  have hi : (X \ F ∩ ((Y ∩ R) \ F)).card ≤ (X ∩ Y).card := by
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_inter, Finset.mem_sdiff] at he ⊢
    exact ⟨he.1.1, he.2.1.1⟩
  have hs : X \ F ∪ (Y ∩ R) \ F ⊆ (X \ F ∪ Y \ F) ∩ R := by
    intro e he
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at he ⊢
    rcases he with h | h
    · exact ⟨.inl h,hx h.1⟩
    · exact ⟨.inr ⟨h.1.1,h.2⟩,h.1.2⟩
  have h : X.card + (Y ∩ R).card ≤
      ((X \ F ∪ Y \ F) ∩ R).card + (X ∩ F).card + (Y ∩ F).card + (X ∩ Y).card := by
    have h₁ := Finset.card_sdiff_add_card_inter X F
    have h₂ := Finset.card_sdiff_add_card_inter (Y ∩ R) F
    have h₃ := Finset.card_union_add_card_inter (X \ F) ((Y ∩ R) \ F)
    have h₄ := Finset.card_le_card hs
    omega
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hr
  linarith only [hr]
theorem L80_m21 (X Y F : Fam n) (a : Block n → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (ha : ∀ e ∈ (X \ F) ∩ (Y \ F), a e ≤ v) :
    let W := X \ F ∪ Y \ F;
    -(W.card : ℝ)*Real.log 2 - (∑ e ∈ W, a e) ≤
      -(X.card : ℝ)*Real.log 2 - (Y.card : ℝ)*Real.log 2 +
      ((X ∩ F).card : ℝ)*Real.log 2 - (∑ e ∈ X \ F, a e) +
      ((Y ∩ F).card : ℝ)*Real.log 2 - (∑ e ∈ Y \ F, a e) +
      ((X ∩ Y).card : ℝ)*(Real.log 2+v) := by
  intro W
  have hs := Finset.sum_union_inter (s₁ := X \ F) (s₂ := Y \ F) (f := a)
  have hu := Finset.sum_le_card_nsmul _ _ _ ha
  rw [nsmul_eq_mul] at hu
  have hi : (X \ F) ∩ (Y \ F) ⊆ X ∩ Y := by
    intro e he
    simp only [Finset.mem_inter, Finset.mem_sdiff] at he ⊢
    exact ⟨he.1.1,he.2.1⟩
  have hc : W.card + ((X \ F) ∩ (Y \ F)).card + (X ∩ F).card + (Y ∩ F).card =
      X.card + Y.card := by
    dsimp only [W]
    rw [Finset.card_union_add_card_inter]
    have hx := Finset.card_sdiff_add_card_inter X F
    have hy := Finset.card_sdiff_add_card_inter Y F
    omega
  have hd := congrArg (fun m : ℕ => (m : ℝ) * Real.log 2) hc
  push_cast at hd
  have hm := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr
    (Finset.card_le_card hi)) (show 0 ≤ Real.log 2+v by linarith [Real.log_two_gt_d9])
  dsimp only [W] at hd ⊢
  linarith only [hd, hm, hs, hu]
theorem L80_m22 (n : ℕ) : Real.exp (eps n/2) ≤ 1 + eps n := by
  have h₀ : 0 ≤ eps n := div_nonneg (L11 n) (by norm_num)
  have h₁ : eps n ≤ 1 := by
    unfold eps err
    linarith only [min_le_left ((1:ℝ)/100) (1 / Real.log n)]
  refine (Real.exp_bound_div_one_sub_of_interval (x := eps n/2)
    (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-eps n/2)]
  nlinarith
theorem L80_m23 (f N B V q ξ E I J α v u C D N' V' w w₁ w₂ : ℝ)
    (hN : 0 < N) (he : ξ = -f/N) (hx : ξ ≤ 0)
    (hI : 0 ≤ I) (hJ : J ≤ I) (ha : 0 ≤ α)
    (hv : v + α - 2*ξ ≤ powN n (-45/100))
    (hm : -4*ξ*powN n (55/100) ≤ eps n/10)
    (hq : q^2*V - 2*q*B + B^2/V ≤ eps n/10)
    (hu : 2*f + C - 4*powN n (55/100) - 2*I ≤ u)
    (hw : w ≤ -f*Real.log 2 - f*Real.log 2 + w₁ + w₂ + I*(Real.log 2+v)) :
    Real.exp (w - 2*E + ξ^2*(N+N') + q^2*(V+V') + ξ*u - q*(2*B+D) +
        J*α + eps n/5) ≤
      (1+eps n) *
      (Real.exp (-f*Real.log 2-f^2/(2*N)-B^2/(2*V)-E) * Real.exp w₁ *
       (Real.exp (-f*Real.log 2-f^2/(2*N)-B^2/(2*V)-E) * Real.exp w₂) *
       Real.exp (I*(Real.log 2+powN n (-45/100))+ξ^2*N'+q^2*V'+ξ*C-q*D)) := by
  have hdiag : ξ^2*N + 2*ξ*f = -(f^2/N) := by
    rw [he]
    field_simp
    ring
  have hh := mul_le_mul_of_nonpos_left hu hx
  have hj := mul_le_mul_of_nonneg_right hJ ha
  have hi := mul_le_mul_of_nonneg_left hv hI
  have h₀ : 0 ≤ eps n := div_nonneg (L11 n) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (L80_m22 n) (by positivity))
  simp only [← Real.exp_add, Real.exp_le_exp]
  have hdiv (a b : ℝ) : a/(2*b) = a/b/2 := by ring
  rw [hdiv (f^2) N, hdiv (B^2) V]
  linarith only [hw, hdiag, hh, hj, hi, hm, hq, h₀]
theorem L80_m24 {α : Type} (s : Finset α) (P Q : α → Prop) (a b : α → ℝ)
    (z r₁ r₂ c M N : ℝ) (hz : 0 ≤ z) (hM : 0 < M) (hN : 0 < N)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hh : av s (fun x => if P x ∧ Q x then a x * b x else 0) ≤
      (1+eps n) * (r₁ * r₂ * c)) :
    av s (fun x => (if P x then min (a x) z / M else 0) *
      (if Q x then min (b x) z / N else 0)) ≤
      (1+eps n) * (r₁ / M * (r₂ / N) * c) := by
  calc
    _ ≤ av s (fun x => (if P x ∧ Q x then a x * b x else 0)/(M*N)) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum ?_
      intro x _
      by_cases h : P x <;> by_cases h' : Q x <;> simp [h,h']
      rw [div_mul_div_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (hb x) hz) (ha x)
    _ = av s (fun x => if P x ∧ Q x then a x * b x else 0)/(M*N) := by
      unfold av
      rw [← Finset.sum_div]
      ring
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right hh (mul_pos hM hN).le).trans ?_
      exact le_of_eq (by ring)
theorem L80_m25 (ha : Normal b H M K r) (hc : 2 ≤ b-1)
    (v α : ℝ) (hv : 0 ≤ v) (hα : 0 ≤ α)
    (hp : ∀ e ∈ free H Finset.univ, penalty b H e ≤ v)
    (hN : 0 < d M)
    (hs : let c := b-1
          let V := nu M c
          let B := (r c : ℝ)
          let q := if y ≤ 46/100 then B/V else 0
          let ξ := -edgesIn c r / d M
          ξ ≤ 0 ∧ v + α - 2*ξ ≤ powN n (-45/100) ∧
          -4*ξ*powN n (55/100) ≤ eps n/10 ∧ q^2*V-2*q*B+B^2/V ≤ eps n/10)
    (joint : ∀ i ∈ (denseTrial b k y H M K r).C, ∀ j ∈ (denseTrial b k y H M K r).C,
      let c := b-1
      let V := nu M c
      let B := (r c : ℝ)
      let q := if y ≤ 46/100 then B/V else 0
      let f := edgesIn c r
      let h := 2*(q*V*d c-f)/d M
      let ξ := -f/d M
      let R := leftV i.1
      let T := leftV j.1
      let P := i.2
      let Q := j.2
      let W := (inside P \ inside H) ∪ (inside Q \ inside H)
      let l := (R ∩ T).card
      av (fibers b H) (fun G => if proper G P ∧ proper G Q then
        domainTilt b H R q h G * domainTilt b H T q h G else 0) ≤
        Real.exp (-(W.card : ℝ) * Real.log 2 - (∑ e ∈ W, penalty b H e) -
          2*(B*n/pwr c) + ξ^2*(d M + d l) + q^2*(V + nu l c) +
          ξ*(((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card) -
          q*(2*B + (countIn c P T + countIn c Q R)) + bigJ c P Q * α + eps n/5)) :
    (denseTrial b k y H M K r).Far (fibers b H) := by
  intro i hi j hj _
  let c := b-1
  let f := edgesIn c r
  let V := nu M c
  let B := (r c : ℝ)
  let q := if y ≤ 46/100 then B/V else 0
  let h := 2*(q*V*d c-f)/d M
  let ξ := -f/d M
  let R := leftV i.1
  let T := leftV j.1
  let P := i.2
  let Q := j.2
  let W := (inside P \ inside H) ∪ (inside Q \ inside H)
  let l := (R ∩ T).card
  let u := ((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card
  let C := ((inside P ∩ pairs T).card : ℝ) + (inside Q ∩ pairs R).card
  let D := countIn c P T + countIn c Q R
  let a := Real.exp (-f*Real.log 2-f^2/(2*d M)-B^2/(2*V)-B*n/pwr c)
  let cost := Real.exp (Ipair P Q*(Real.log 2+powN n (-45/100)) +
    ξ^2*d l+q^2*nu l c+ξ*C-q*D)
  have unpack (x : Item n) (hx : x ∈ (denseTrial b k y H M K r).C) :
      (leftV x.1).card = M ∧ x.2 ∈ shapes (leftV x.1) K c r ∧ admB b H x.2 := by
    change x ∈ tokens (retained b k y H M K) K c r (admB b H) at hx
    obtain ⟨hd,h'⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨(Finset.mem_filter.mp hd).2.1,h'⟩
  obtain ⟨hr,hi',hi''⟩ := unpack i hi
  obtain ⟨ht,hj',hj''⟩ := unpack j hj
  have h₁ := (ha R hr).1
  have h₂ := (ha T ht).1
  refine L80_m24 (n := n) (fibers b H) (fun G => proper G P) (fun G => proper G Q)
    (domainTilt b H R q h) (domainTilt b H T q h) (Real.exp (powN n (1/5)))
    (a * partWeight b H P) (a * partWeight b H Q) cost
    (normalizer b H K r R) (normalizer b H K r T) (Real.exp_pos _).le h₁ h₂
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) ?_
  refine (joint i hi j hj).trans ?_
  obtain ⟨hdP,hP,hfP⟩ := L80_m17 hi'
  obtain ⟨hdQ,hQ,hfQ⟩ := L80_m17 hj'
  have hJ := L80_m18 hc hdP hdQ
  have hf₁ : ((inside P ∩ inside H).card : ℝ) ≤ powN n (55/100) := by
    rw [Finset.inter_comm]
    exact hi''.2.1
  have hf₂ : ((inside Q ∩ inside H).card : ℝ) ≤ powN n (55/100) := by
    rw [Finset.inter_comm]
    exact hj''.2.1
  have hu : 2*f + C - 4*powN n (55/100) - 2*Ipair P Q ≤ u := by
    have ha₁ := L80_m20 (inside P) (inside Q) (inside H) (pairs R) hP
    have ha₂ := L80_m20 (inside Q) (inside P) (inside H) (pairs T) hQ
    rw [Finset.union_comm, Finset.inter_comm (inside Q) (inside P)] at ha₂
    dsimp only [C, u, W, Ipair, P, Q, f] at ha₁ ha₂ hf₁ hf₂ ⊢
    linarith only [ha₁, ha₂, hfP, hfQ, hf₁, hf₂]
  have hw := L80_m21 (inside P) (inside Q) (inside H) (penalty b H) v hv
    (by
      intro e he
      obtain ⟨he₁,he₂⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp he).1
      exact hp e (Finset.mem_sdiff.mpr ⟨L80_m6 P he₁,he₂⟩))
  obtain ⟨hx,hv',hm,hq⟩ := hs
  rw [L80_m19 b H hi''.1, L80_m19 b H hj''.1]
  refine L80_m23 f (d M) B V q ξ (B*n/pwr c) (Ipair P Q) (bigJ c P Q) α v u C D
    (d l) (nu l c) _ _ _ hN rfl hx (Nat.cast_nonneg _) hJ hα hv' hm hq hu ?_
  dsimp only [P, Q] at hw ⊢
  rw [hfP, hfQ] at hw
  dsimp only [f, Ipair]
  linarith only [hw]
theorem L80_m26 {α : Type} [DecidableEq α] (D A B : Finset α) (h : ℝ) (k : α → ℝ) :
    (∑ e ∈ D, ((if e ∈ A then h else 0) + (if e ∈ B then h else 0)) * k e) =
      h*((∑ e ∈ D ∩ A, k e)+(∑ e ∈ D ∩ B, k e)) := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_ite_mem,
    mul_add, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
theorem L80_m27 {α : Type} [DecidableEq α] (D A B : Finset α) (h : ℝ) :
    (∑ e ∈ D, ((if e ∈ A then h else 0) + (if e ∈ B then h else 0))^2/8) =
      h^2/8 * (((D ∩ A).card : ℝ) + (D ∩ B).card + 2*(↑(D ∩ (A ∩ B)).card : ℝ)) := by
  have hc (S : Finset α) :
      ((D ∩ S).card : ℝ) = ∑ e ∈ D, if e ∈ S then (1:ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hc, hc, hc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]; ring
theorem L80_m28 (R : Block n) (H : Fam n) : free H R ⊆ free H Finset.univ := by
  intro e he
  obtain ⟨hs,hf⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨Finset.powersetCard_mono (Finset.subset_univ R) hs,hf⟩
theorem L80_m29 (R T : Block n) :
    pairs (R ∩ T) = pairs R ∩ pairs T := by
  ext e
  simp only [pairs, Finset.mem_powersetCard, Finset.mem_inter]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨⟨fun _ hi => (Finset.mem_inter.mp (h hi)).1,hc⟩,
      ⟨fun _ hi => (Finset.mem_inter.mp (h hi)).2,hc⟩⟩
  · rintro ⟨⟨hr,hc⟩,ht⟩
    exact ⟨fun _ hi => Finset.mem_inter.mpr ⟨hr hi,ht.1 hi⟩,hc⟩
theorem L80_m30 (R T : Block n) (H : Fam n) (h : ℝ) :
    (∑ e ∈ free H Finset.univ, ((if e ∈ free H R then h else 0) +
        (if e ∈ free H T then h else 0))^2/8) ≤
      h^2/8 * (d R.card + d T.card + 2*d (R ∩ T).card) := by
  have hc (U : Block n) : ((pairs U).card : ℝ) = d U.card := by
    rw [pairs, Finset.card_powersetCard, d]
  have hs (U : Block n) : free H Finset.univ ∩ free H U ⊆ pairs U :=
    fun _ he => (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1
  have hi : free H Finset.univ ∩ (free H R ∩ free H T) ⊆ pairs (R ∩ T) := by
    rw [L80_m29]
    exact Finset.inter_subset_right.trans (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
  rw [L80_m27, ← hc, ← hc, ← hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (Nat.cast_le.mpr (Finset.card_le_card (hs R)))
    (Nat.cast_le.mpr (Finset.card_le_card (hs T))))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hi)) (by norm_num))
theorem L80_m31 (x : ℝ) : |Real.exp x / (1+Real.exp x) - 1/2| ≤ |x| := by
  have h₁ := Real.add_one_le_exp x
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self x) (Real.exp_pos x).le
  have h₄ := mul_nonneg (abs_nonneg x) (Real.exp_pos x).le
  have hp : 0 < 1 + Real.exp x := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    linarith only [h₁, h₄, abs_nonneg x, neg_le_abs x]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [h₂, h₃, h₄, abs_nonneg x]
theorem L80_m32 (h : ℝ) (hb : 2*|h| ≤ (L n)^6/n)
    (R T : Block n) (H : Fam n) (e : Block n) :
    |(if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0)| ≤ (L n)^6/n := by
  refine (abs_add_le _ _).trans ?_
  split <;> split <;> (try simp only [abs_zero]) <;> linarith only [hb,abs_nonneg h]
theorem L80_m33 (he : (fibers b H).Nonempty) (ht : bitTilt b H)
    (R T : Block n) (hr : R.card = M) (hs : T.card = M) (h : ℝ)
    (hb : 2*|h| ≤ (L n)^6/n) :
    let x := fun e => (if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0)
    let μ := fun S => ∑ e ∈ free H S, (1+bias b H e)/2
    av (fibers b H) (fun G => Real.exp
      (∑ e ∈ pairs (Finset.univ : Block n), if indep G e then x e else 0)) ≤
      Real.exp (h*(μ R + μ T)+h^2/4*(d M+d (R ∩ T).card)+eps n/100) := by
  intro x μ
  let D := free H Finset.univ
  have hh := (abs_le.mp (ht.2 x (fun e _ => L80_m32 h hb R T H e))).2
  have hv (G : Graph n) :
      (∑ e ∈ pairs (Finset.univ : Block n), if indep G e then x e else 0) =
        ∑ e ∈ D, if indep G e then x e else 0 := by
    symm
    refine Finset.sum_subset (Finset.sdiff_subset (t := inside H)) ?_
    intro e _ he'
    have h₁ : e ∉ free H R := fun hx => he' (L80_m28 R H hx)
    have h₂ : e ∉ free H T := fun hx => he' (L80_m28 T H hx)
    simp [x,h₁,h₂]
  have hp : 0 < av (fibers b H) (fun G => Real.exp
      (∑ e ∈ D, if indep G e then x e else 0)) :=
    div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) he)
      (Nat.cast_pos.mpr (Finset.card_pos.mpr he))
  simp only [hv]
  rw [← Real.log_le_iff_le_exp hp]
  have hlin : (∑ e ∈ D, x e*(1+bias b H e)/2) = h*(μ R + μ T) := by
    simp only [mul_div_assoc, x]
    rw [L80_m26 D (free H R) (free H T) h (fun e => (1+bias b H e)/2),
        Finset.inter_eq_right.mpr (L80_m28 R H),
        Finset.inter_eq_right.mpr (L80_m28 T H)]
  have hquad := L80_m30 R T H h
  rw [hr,hs] at hquad
  rw [Finset.sum_add_distrib, hlin] at hh
  change (∑ e ∈ D, (x e)^2/8) ≤ _ at hquad
  linarith only [hh,hquad]
theorem L80_m34 (R T : Block n) (H : Fam n) (h : ℝ) (W : Fam n)
    (hd : Disjoint W (inside H)) :
    (∑ e ∈ W, ((if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0))) =
      h*(((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card) := by
  have he (S : Block n) : W ∩ free H S = W ∩ pairs S := by
    ext i
    simp only [Finset.mem_inter, free, Finset.mem_sdiff]
    exact ⟨fun h' => ⟨h'.1,h'.2.1⟩,
      fun h' => ⟨h'.1,h'.2,Finset.disjoint_left.mp hd h'.1⟩⟩
  simpa only [he, Finset.sum_const, nsmul_eq_mul, mul_one] using
    L80_m26 W (free H R) (free H T) h (fun _ => 1)
theorem L80_m35 (G : Graph n) (H : Fam n) (R T : Block n) (h : ℝ) :
    let x := fun e => (if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0)
    (∑ e ∈ pairs (Finset.univ : Block n), if indep G e then x e else 0) =
      h*(num (free H R) (indep G)+num (free H T) (indep G)) := by
  intro x
  have hs (S : Block n) : free H S ⊆ pairs (Finset.univ : Block n) :=
    fun _ he => Finset.powersetCard_mono (Finset.subset_univ S) (Finset.mem_sdiff.mp he).1
  have hl := L80_m26 (pairs (Finset.univ : Block n)) (free H R) (free H T)
    h (fun e => if indep G e then 1 else 0)
  simp only [Finset.inter_eq_right.mpr (hs R), Finset.inter_eq_right.mpr (hs T),
    mul_ite, mul_one, mul_zero] at hl
  rw [L7, L7]
  exact hl
theorem L80_m36 (G : Graph n) (S : Fam n) :
    num S (fun U => pairs U ⊆ absent G Finset.univ) = num S (indep G) := by
  have he : (fun U => pairs U ⊆ absent G Finset.univ) = indep G := by
    funext U
    exact propext (L80_m4 G U).symm
  rw [he]
theorem L80_m37 (he : (fibers b H).Nonempty) (G : Graph n) (hg : G ∈ fibers b H)
    (P Q : Fam n) : proper G P ∧ proper G Q ↔
      ((inside P \ inside H) ∪ (inside Q \ inside H)) ⊆ absent G Finset.univ := by
  have hF := ((L80_m9 he G).mp hg).1
  have hs (A : Fam n) :
      inside A \ inside H ⊆ absent G Finset.univ ↔ proper G A := by
    rw [L80_m5]
    refine ⟨?_,fun h _ hm => h (Finset.mem_sdiff.mp hm).1⟩
    intro h e hm
    by_cases he' : e ∈ inside H
    · exact hF he'
    · exact h (Finset.mem_sdiff.mpr ⟨hm,he'⟩)
  rw [← hs, ← hs]
  constructor
  · exact fun h => Finset.union_subset h.1 h.2
  · exact fun h => ⟨fun _ he' => h (Finset.mem_union.mpr (.inl he')),
      fun _ he' => h (Finset.mem_union.mpr (.inr he'))⟩
theorem L80_m38 (he : (fibers b H).Nonempty) (ht : bitTilt b H)
    (R T : Block n) (hr : R.card = M) (hs : T.card = M)
    (P Q : Fam n) (q h ξ u : ℝ) (hb : 2*|h| ≤ (L n)^6/n)
    (hz : let W := (inside P \ inside H) ∪ (inside Q \ inside H)
          let x := fun e => (if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0)
          let p := fun e => Real.exp (x e) / (1 + Real.exp (x e))
          let Z := fun S (A : Fam n) => num (clean (b-1) H S) (fun U => pairs U ⊆ A)
          let z := fun A => Real.exp (-q*(Z R A+Z T A))
          let a := fun S => (clean (b-1) H S).card / pwr (Nat.choose (b-1) 2)
          let t := h/2 - ξ
          let U := ((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card
          (∑ G ∈ allG n with (∀ V ∈ tests b H, ¬free H V ⊆ (absent G Finset.univ ∪ W)),
              likelihood p G * z (absent G Finset.univ ∪ W ∪ inside H)) ≤
            Real.exp (u - q*(a R+a T) + q*(centerB b H R+centerB b H T) -
              t*U + (t^2-h*t)*(d M+d (R ∩ T).card)) * avoidMass b H ∅ p) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let U := ((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card
    av (fibers b H) (fun G => if proper G P ∧ proper G Q then
        domainTilt b H R q h G * domainTilt b H T q h G else 0) ≤
      Real.exp (-(W.card : ℝ)*Real.log 2 + u + ξ^2*(d M+d (R ∩ T).card) +
        ξ*U + eps n/100) := by
  intro W U
  let x := fun e => (if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0)
  let Z := fun S (A : Fam n) => num (clean (b-1) H S) (fun V => pairs V ⊆ A)
  let z := fun A => Real.exp (-q*(Z R A+Z T A))
  let a := fun S => (clean (b-1) H S).card / pwr (Nat.choose (b-1) 2)
  let μ := fun S => ∑ e ∈ free H S, (1+bias b H e)/2
  let l := fun S => h*μ S - q*a S + q*centerB b H S
  let t := h/2 - ξ
  let v := u - q*(a R+a T) + q*(centerB b H R+centerB b H T) -
    t*U + (t^2-h*t)*(d M+d (R ∩ T).card)
  let Y := fun G : Graph n =>
    Real.exp (∑ e ∈ pairs (Finset.univ : Block n), if indep G e then x e else 0)
  have hw : W ⊆ pairs (Finset.univ : Block n) :=
    Finset.union_subset (fun _ he' => L80_m6 P (Finset.mem_sdiff.mp he').1)
      (fun _ he' => L80_m6 Q (Finset.mem_sdiff.mp he').1)
  have hd : Disjoint W (inside H) := by
    apply Finset.disjoint_left.mpr
    intro e he'
    rcases Finset.mem_union.mp he' with h' | h' <;> exact (Finset.mem_sdiff.mp h').2
  have hv := L80_m16 he x W hw hd z v hz
  have hm := L80_m33 he ht R T hr hs h hb
  calc
    _ = Real.exp (-(l R+l T)) *
        av (fibers b H) (fun G => if W ⊆ absent G Finset.univ
          then Y G*z (absent G Finset.univ) else 0) := by
      unfold av
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro G hG
      simp only [L80_m37 he G hG P Q]
      by_cases hw' : W ⊆ absent G Finset.univ
      · change (if W ⊆ absent G Finset.univ then _ else _) = _
        rw [if_pos hw', if_pos hw']
        have hy : Y G = Real.exp (h*(num (free H R) (indep G)+num (free H T) (indep G))) :=
          congrArg Real.exp (L80_m35 G H R T h)
        rw [hy]
        simp only [domainTilt, z, Z, L80_m36, ← Real.exp_add, l, μ, a]
        congr 1
        ring
      · change (if W ⊆ absent G Finset.univ then _ else _) = _
        rw [if_neg hw', if_neg hw', mul_zero]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
      have heq : (∑ e ∈ W, x e) = h*U := L80_m34 R T H h W hd
      simp only [← Real.exp_add, Real.exp_le_exp, heq, l, v, t, μ]
      exact le_of_eq (by ring)
theorem L80_m39 (he : (fibers b H).Nonempty) (ht : bitTilt b H)
    (hf : Forcing b H M K r)
    (R T : Block n) (hr : R.card = M) (hs : T.card = M)
    (P Q : Fam n) (hp : Legal b H M K r P) (hq : Legal b H M K r Q)
    (ξ : ℝ) (hb : 2*|2*ξ| ≤ (L n)^6/n) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let U := ((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card
    let B := (r (b-1) : ℝ)
    av (fibers b H) (fun G => if proper G P ∧ proper G Q then
        domainTilt b H R 0 (2*ξ) G * domainTilt b H T 0 (2*ξ) G else 0) ≤
      Real.exp (-(W.card : ℝ)*Real.log 2 - (∑ e ∈ W, penalty b H e) -
        2*(B*n/pwr (b-1)) + ξ^2*(d M+d (R ∩ T).card) + ξ*U +
        bigJ (b-1) P Q * powN n (-9/10) + eps n/5) := by
  intro W U B
  let v := -(∑ e ∈ W, penalty b H e) - 2*(B*n/pwr (b-1)) +
    bigJ (b-1) P Q * powN n (-9/10) + eps n/100
  have hv : 0 ≤ eps n := div_nonneg (L11 n) (by norm_num)
  refine (L80_m38 he ht R T hr hs P Q 0 (2*ξ) ξ v hb ?_).trans ?_
  · intro W' x p Z z a t U'
    have hnear (e : Block n) : |p e - 1/2| ≤ (L n)^6/n :=
      (L80_m31 (x e)).trans (L80_m32 (2*ξ) hb R T H e)
    have hp' (e : Block n) : 0 < p e ∧ p e < 1 :=
      ⟨(L80_m14 (x e)).1, (L80_m14 (x e)).2.1⟩
    have ht' : t = 0 := by dsimp only [t]; ring
    have hj : avoidMass b H W' p / avoidMass b H ∅ p ≤ Real.exp v :=
      (hf p hnear P hp).2.2 Q hq
    have h' := (div_le_iff₀ (L80_m11 he p hp')).mp hj
    simpa only [avoidMass, z, neg_zero, zero_mul, Real.exp_zero, mul_one, ht',
      mul_zero, add_zero, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using h'
  · apply Real.exp_le_exp.mpr
    dsimp only [v]
    linarith only [hv]
theorem L80_m40 (hn : cutoff ≤ n) : (1000000000000 : ℝ) ≤ Real.log n := by
  let F := fun m : ℕ => 2 ^ m
  have hstep (m : ℕ) : m ≤ F m := Nat.lt_two_pow_self.le
  have base (k : ℕ) (hk : 50 ≤ k) : 10000000000000 ≤ F k :=
    (show 10000000000000 ≤ (2:ℕ)^50 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) hk)
  have h₀ := base 10000 (by norm_num)
  have h₁ : F (F 10000) ≤ cutoff := by
    unfold cutoff
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact (hstep (F (F 10000))).trans
      ((hstep (F (F (F 10000)))).trans (hstep (F (F (F (F 10000))))))
  have h₂ : (2:ℝ) ^ (F 10000) ≤ n := by
    exact_mod_cast h₁.trans hn
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at h₃
  have h₄ : (10000000000000:ℝ) ≤ (F 10000 : ℝ) := by exact_mod_cast h₀
  have h₅ := mul_le_mul h₄ Real.log_two_gt_d9.le (by norm_num) (Nat.cast_nonneg _)
  linarith only [h₃,h₅]
theorem L80_m41 (hn : cutoff ≤ n) :
    1 < (n:ℝ) ∧ 10^10 ≤ L n ∧ 10^8*(L n)^2 ≤ powN n (1/1000) := by
  have h₁ := L80_m40 hn
  have h₂ : 1 < (n : ℝ) := by
    have ht := Real.add_one_le_exp (Real.log (n:ℝ))
    have hp : 0 < (n:ℝ) := by
      by_contra! h
      have he : (n : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [he, Real.log_zero] at h₁
      norm_num at h₁
    rw [Real.exp_log hp] at ht
    linarith
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh : 10^10 ≤ L n := (le_div_iff₀ hp).mpr (by linarith [Real.log_two_lt_d9])
  have hl : L n ≤ 2*Real.log n := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [Real.log_two_gt_d9]
  have hll : 0 < L n := by linarith
  have hh' := Real.log_le_rpow_div hll.le (by norm_num : (0:ℝ) < 1/2)
  have hsq : (L n ^ ((1:ℝ)/2))^2 = L n := by
    rw [← Real.rpow_mul_natCast hll.le]
    norm_num
  have ha : L n ^ ((1:ℝ)/2) ≤ L n / 10000 := by
    linarith only [hsq, hh, sq_nonneg (L n ^ ((1:ℝ)/2) - 10000)]
  have hlog : Real.log (L n) ≤ L n / 5000 := by linarith
  refine ⟨h₂,hh,?_⟩
  unfold powN
  rw [Real.rpow_def_of_pos (by linarith), ← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hten := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  norm_num
  linarith
theorem L80_m42 (u : Batch n b k y H M K r) (ht : bitTilt b H)
    (ha : Normal b H M K r) (hf : Forcing b H M K r) (hy : 46/100 < y)
    (hc : 2 ≤ b-1) (hN : 0 < d M)
    (v : ℝ) (hv : 0 ≤ v) (hp : ∀ e ∈ free H Finset.univ, penalty b H e ≤ v)
    (hs : let ξ := -edgesIn (b-1) r / d M
          ξ ≤ 0 ∧ v + powN n (-9/10) - 2*ξ ≤ powN n (-45/100) ∧
          -4*ξ*powN n (55/100) ≤ eps n/10 ∧ (r (b-1):ℝ)^2/nu M (b-1) ≤ eps n/10 ∧
          2*|2*ξ| ≤ (L n)^6/n) :
    (denseTrial b k y H M K r).Far (fibers b H) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  refine L80_m25 ha hc v (powN n (-9/10)) hv (by unfold powN; positivity) hp hN ?_ ?_
  · simp only [if_neg (not_le.mpr hy), zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul,
      mul_zero, sub_zero, zero_add]
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro i hi j hj
  have unpack (x : Item n) (hx : x ∈ (denseTrial b k y H M K r).C) :
      (leftV x.1).card = M ∧ Legal b H M K r x.2 := by
    change x ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hx
    obtain ⟨hd,hp',ha'⟩ := (Finset.mem_filter.mp hx).2
    have hh := (Finset.mem_filter.mp hd).2.1
    exact ⟨hh,ha',leftV x.1,hh,hp'⟩
  obtain ⟨hr,hp'⟩ := unpack i hi
  obtain ⟨hs,hq'⟩ := unpack j hj
  have he := L80_m39 u.he ht hf _ _ hr hs i.2 j.2 hp' hq' _ h₅
  simp only [if_neg (not_le.mpr hy), zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul,
    zero_sub, sub_zero, add_zero, mul_div_assoc]
  simpa only [mul_div_assoc] using he
theorem L80_m43 (hn : 1 < (n:ℝ)) (x y : ℝ) :
    powN n x * powN n y = powN n (x+y) :=
  (Real.rpow_add (by linarith : 0 < (n:ℝ)) x y).symm
theorem L80_m44 (hn : cutoff ≤ n) {x y a : ℝ}
    (ha : a ≤ 10^8*(L n)^2) (h : x+1/1000 ≤ y) :
    a * powN n x ≤ powN n y := by
  obtain ⟨h₁,_,h₂⟩ := L80_m41 hn
  have h₃ : 0 ≤ powN n x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine (mul_le_mul_of_nonneg_right (ha.trans h₂) h₃).trans ?_
  rw [L80_m43 h₁]
  exact Real.rpow_le_rpow_of_exponent_le h₁.le (by linarith)
theorem L80_m45 (hn : cutoff ≤ n) (h : Dense n b y) :
    4 ≤ b-1 ∧ (b:ℝ) ≤ 2*L n ∧ powN n (1998/1000) ≤ pwr (b-1) := by
  obtain ⟨h₁,h₂,h₃⟩ := L80_m41 hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hl : 0 < L n := by linarith
  have ht := Real.log_two_gt_d9
  have ht' := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  have h₄ := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by linarith : (2:ℝ)^2 ≤ L n)
  rw [Real.log_pow] at h₄
  norm_num at h₄
  have h₅ : (L n)^2 ≤ powN n (1/1000) := by
    linarith only [h₃,sq_nonneg (L n)]
  have h₆ := Real.log_le_log (by positivity) h₅
  rw [Real.log_pow, powN, Real.log_rpow hn'] at h₆
  norm_num at h₆
  have heq : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ hp.ne'
  have hlo := L80_m40 hn
  obtain ⟨hx,hy⟩ := abs_le.mp h.1
  unfold g at hx hy
  have hx' := mul_le_mul_of_nonneg_right hx hp.le
  have hy' := mul_le_mul_of_nonneg_right hy hp.le
  rw [sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hx' hy'
  have h₇ : 5 ≤ b := by
    by_contra! hb
    have hb' : (b:ℝ) ≤ 5 := by exact_mod_cast hb.le
    linarith only [mul_le_mul_of_nonneg_right hb' hp.le,hx',heq,hlo,ht',h₆]
  refine ⟨by omega, (mul_le_mul_iff_left₀ hp).mp ?_, ?_⟩
  · linarith only [hy',ht,h₄]
  · rw [powN, pwr, Real.rpow_def_of_pos hn', ← Real.le_log_iff_exp_le (by positivity),
      Real.log_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    linarith only [hx',h₆,ht',heq,hlo]
theorem L80_m46 (hn : cutoff ≤ n) (h : Dense n b y) :
    2 ≤ b-1 ∧ (b:ℝ) ≤ 2*L n ∧ powN n (1998/1000) ≤ pwr (b-1) :=
  ⟨le_trans (by norm_num : 2 ≤ 4) (L80_m45 hn h).1, (L80_m45 hn h).2⟩
theorem L80_m47 (hn : cutoff ≤ n) (a : ℕ) (ha : 85*n ≤ 100*a) :
    (n:ℝ)^2/4 ≤ d a ∧ 0 < d a := by
  have hn' := (L80_m41 hn).1
  have h₀ := Real.add_one_le_exp (Real.log (n:ℝ))
  rw [Real.exp_log (by linarith)] at h₀
  have h₁ := L80_m40 hn
  have ha' : 85*(n:ℝ) ≤ 100*(a:ℝ) := by exact_mod_cast ha
  have h₂ : (n:ℝ)^2/4 ≤ d a := by
    rw [d, Nat.cast_choose_two]
    have hc : 0 ≤ (a:ℝ)-4*(n:ℝ)/5 := by linarith only [ha',hn']
    have hd : 0 ≤ (a:ℝ)+4*(n:ℝ)/5-1 := by linarith only [hc,hn']
    have hf : 0 ≤ (n:ℝ) * ((n:ℝ)-100) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [h₀,h₁])
    linarith only [hf, mul_nonneg hc hd,Nat.cast_nonneg (α := ℝ) n]
  exact ⟨h₂,lt_of_lt_of_le (by positivity) h₂⟩
theorem L80_m48 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) :
    (r (b-1):ℝ) ≤ n ∧ 0 ≤ edgesIn (b-1) r ∧
      edgesIn (b-1) r ≤ 2*(L n)^2*n := by
  obtain ⟨hc,hb,_⟩ := L80_m46 hn h
  have hs := u.prof.1.2.1
  have hm := u.params.2.1
  have hr : (∑ i ∈ Finset.Icc 1 (b-1), r i) ≤ n := by
    refine le_trans ?_ (hs.le.trans hm)
    apply Finset.sum_le_sum
    intro i hi
    have hai := (Finset.mem_Icc.mp hi).1
    simpa using Nat.mul_le_mul hai (le_refl (r i))
  refine ⟨Nat.cast_le.mpr ?_, Finset.sum_nonneg (fun i _ => by unfold d; positivity), ?_⟩
  · refine le_trans ?_ hr
    exact Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by omega,le_refl _⟩)
  · have hsum : (∑ i ∈ Finset.Icc 1 (b-1), (r i:ℝ)) ≤ n := by exact_mod_cast hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*(L n)^2 by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : (i:ℝ) ≤ b := Nat.cast_le.mpr ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _))
    change (r i : ℝ) * d i ≤ 2*(L n)^2 * r i
    rw [mul_comm (r i : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [d, Nat.cast_choose_two]
    linarith only [sq_le_sq' (show -(2*L n) ≤ (i:ℝ) by linarith only [hi',hb,Nat.cast_nonneg (α := ℝ) i])
      (hi'.trans hb), Nat.cast_nonneg (α := ℝ) i]
theorem L80_m49 (hn : cutoff ≤ n) {x y : ℝ} (h : x ≤ y) :
    powN n x ≤ powN n y :=
  Real.rpow_le_rpow_of_exponent_le (L80_m41 hn).1.le h
theorem L80_m50 (hn : cutoff ≤ n) {x y a : ℝ}
    (ha : a ≤ 100000) (h : x+1/1000 ≤ y) : a * powN n x ≤ powN n y := by
  apply L80_m44 hn _ h
  have hl := (L80_m41 hn).2.1
  linarith only [hl,ha,sq_nonneg (L n - 1)]
theorem L80_m51 (M n j : ℕ) (x : ℝ) (hx : 0 ≤ x) (hm : M ≤ n)
    (h : x*(n:ℝ)+j ≤ M) :
    x^j*(n.choose j : ℝ) ≤ M.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at h
    have hj : j ≤ M := (Nat.cast_le (α := ℝ)).mp (by linarith [mul_nonneg hx (Nat.cast_nonneg (α := ℝ) n)])
    have hj' := hj.trans hm
    have h₁ := ih (by linarith)
    have h₂ : x*((n:ℝ)-j) ≤ (M:ℝ)-j := by linarith [mul_nonneg hx (Nat.cast_nonneg (α := ℝ) j)]
    have h₃ := mul_le_mul h₁ h₂ (by
      have : (j:ℝ) ≤ n := by exact_mod_cast hj'
      exact mul_nonneg hx (sub_nonneg.mpr this)) (Nat.cast_nonneg _)
    have he (a : ℕ) (haj : j ≤ a) :
        (a.choose (j+1):ℝ)*((j:ℝ)+1) = (a.choose j:ℝ)*((a:ℝ)-j) := by
      rw [← Nat.cast_sub haj]
      exact_mod_cast Nat.choose_succ_right_eq a j
    apply (mul_le_mul_iff_left₀ (show 0 < (j:ℝ)+1 by positivity)).mp
    rw [mul_assoc, he n hj', he M hj, pow_succ]
    linarith only [h₃]
theorem L80_m52 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    let x := (1-pad y)*(999/1000)
    0 < x ∧ x ≤ 1 ∧ x*(n:ℝ)+((b-1:ℕ):ℝ) ≤ M := by
  intro x
  have h₀ := hm.2.1
  have hp : 0 ≤ pad y := by unfold pad; linarith only [hm.1]
  obtain ⟨P,hP⟩ := u.ne
  simp only [retained, chosen, packs, Finset.mem_filter] at hP
  have h₂ := hP.2.1
  have h₃ := hP.1.1.2.2
  have h₄ : M + (unionV P).card = n := by
    unfold leftV at h₂
    rw [← h₂, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.sub_add_cancel (Finset.card_le_card (Finset.subset_univ _)), Finset.card_univ,
      Fintype.card_fin]
  have h₅ : (M:ℝ) + (unionV P).card = (n:ℝ) := by exact_mod_cast h₄
  have h₆ := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨hn',hl,hL⟩ := L80_m41 hn
  have hb := (L80_m46 hn h).2.1
  have h₇ : powN n (1/1000) ≤ (n:ℝ) :=
    (L80_m49 hn (show (1:ℝ)/1000 ≤ 1 by norm_num)).trans (Real.rpow_one _).le
  have h₈ : 10000*L n ≤ (n:ℝ) := by linarith only [hL,h₇,hl,sq_nonneg (L n-1)]
  dsimp only [x]
  refine ⟨by linarith only [h₀],by linarith only [hp],?_⟩
  linarith only [h₃,h₅,h₆,hb,h₈,hl,(Nat.cast_le (α := ℝ)).mpr (Nat.sub_le b 1)]
theorem L80_m53 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    powN n (-lam y - 4/1000) ≤ ((1-pad y)*(999/1000))^(b-1) := by
  obtain ⟨hx,hx',_⟩ := L80_m52 hn h hm u
  obtain ⟨hn',hl,_⟩ := L80_m41 hn
  have ht := Real.log_two_gt_d9
  have ht' : 0 < Real.log 2 := by linarith only [ht]
  have h₀ := (div_lt_iff₀ ht').mp hm.2.2.1
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ((999/1000:ℝ)⁻¹))
  rw [Real.log_inv] at h₁
  have h₂ : (-lam y - 4/1000)*Real.log 2 ≤ 2*Real.log ((1-pad y)*(999/1000)) := by
    rw [Real.log_mul (by linarith only [hm.2.1]) (by norm_num)]
    linarith only [ht,h₀,h₁]
  have h₃ : ((b-1:ℕ):ℝ) ≤ 2*L n :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (L80_m46 hn h).2.1
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L n by linarith only [hl])
  have h₅ := mul_le_mul_of_nonpos_right h₃ (Real.log_nonpos hx.le hx')
  have h₆ : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ ht'.ne'
  rw [powN, Real.rpow_def_of_pos (by linarith only [hn']),
    ← Real.le_log_iff_exp_le (by positivity), Real.log_pow, ← h₆]
  linarith only [h₄,h₅]
theorem L80_m54 (n c : ℕ) : nu n (c+1) * pwr c ≤ nu n c * n := by
  have h : n.choose (c+1) ≤ n.choose c * n := by
    calc
      _ ≤ n.choose (c+1)*(c+1) := by
        simpa using Nat.mul_le_mul (le_refl (n.choose (c+1))) (show 1 ≤ c+1 by omega)
      _ = n.choose c * (n-c) := Nat.choose_succ_right_eq n c
      _ ≤ _ := Nat.mul_le_mul (le_refl _) (Nat.sub_le _ _)
  have h' : (n.choose (c+1):ℝ) ≤ (n.choose c:ℝ)*n := by exact_mod_cast h
  have he : -d (c+1) + (c:ℝ) = -d c := by
    simp only [d, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    ring
  unfold nu pwr
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2), he,
    mul_right_comm (n.choose c:ℝ)]
  exact mul_le_mul_of_nonneg_right h' (by positivity)
theorem L80_m55 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    powN n (1817/1000) ≤ nu M (b-1) ∧ powN n (1548/1000+y) ≤ nu M (b-1) := by
  have hn' := (L80_m41 hn).1
  obtain ⟨hx,_,hm'⟩ := L80_m52 hn h hm u
  have h₁ := L80_m51 M n (b-1) _ hx.le u.params.2.1 hm'
  have h₂ : powN n (-lam y - 4/1000) * nu n (b-1) ≤ nu M (b-1) := by
    unfold nu
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (L80_m53 hn h hm u) (Nat.cast_nonneg _)).trans h₁
  have h₃ := L80_m54 n (b-1)
  have hb := L80_m46 hn h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b), h.2.1] at h₃
  have h₄ := (mul_le_mul_of_nonneg_left hb.2.2
    (show 0 ≤ powN n (1+y) by unfold powN; positivity)).trans h₃
  have bound (z : ℝ) (hz : z ≤ 1994/1000 + y - lam y) : powN n z ≤ nu M (b-1) := by
    apply (mul_le_mul_iff_left₀ (by linarith only [hn'] : 0 < (n:ℝ))).mp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ powN n (-lam y - 4/1000) by unfold powN; positivity))
    rw [show powN n z * n = powN n (z+1) by
      rw [← L80_m43 hn',show powN n 1 = n from Real.rpow_one _],
      L80_m43 hn' (1+y), L80_m43 hn']
    exact L80_m49 hn (by linarith only [hz])
  have hl : lam y ≤ 442/1000 := by
    unfold lam row
    split_ifs <;> norm_num
  exact ⟨bound _ (by linarith only [hm.2.2.2.1]),bound _ (by linarith only [hl])⟩
theorem L80_m56 (hn : cutoff ≤ n) {x : ℝ} (hx : x ≤ -1/1000) :
    powN n x ≤ eps n/10 := by
  have hl := L80_m40 hn
  obtain ⟨hn',hL,_⟩ := L80_m41 hn
  have ht : 0 < Real.log n := by linarith
  have h₁ : L n * Real.log 2 = Real.log n :=
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have h₂ : Real.log n ≤ L n := by
    nlinarith only [h₁, Real.log_two_lt_d9, hL]
  have h₃ : 1000*Real.log n ≤ 10^8*(L n)^2 := by nlinarith only [hL,h₂]
  have h₄ := L80_m44 hn (x := x) (y := 0) h₃ (by linarith)
  have h₅ : powN n 0 = 1 := Real.rpow_zero _
  rw [h₅] at h₄
  have h₆ : 1/Real.log n ≤ 1/100 := by
    rw [div_le_iff₀ ht]
    linarith only [hl]
  rw [eps, err, min_eq_right h₆, le_div_iff₀ (by norm_num : (0:ℝ)<10),
    le_div_iff₀ (by norm_num : (0:ℝ)<100), le_div_iff₀ ht]
  linarith only [h₄]
theorem L80_m57 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (hy : 46/100 < y) :
    (r (b-1):ℝ)^2 / nu M (b-1) ≤ eps n/10 := by
  have h₀ := (L80_m55 hn h hm u).2
  have hn' := (L80_m41 hn).1
  have h₁ := (L80_m48 hn h u).1
  have h₂ : 0 < powN n (1548/1000+y) :=
    Real.rpow_pos_of_pos (by linarith : 0 < (n:ℝ)) _
  refine le_trans ?_ (L80_m56 hn (x := 2-(1548/1000+y)) (by linarith))
  unfold powN
  rw [Real.rpow_sub (by linarith : 0 < (n:ℝ)), Real.rpow_two]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (h₂.le.trans h₀)).trans (div_le_div_of_nonneg_left (sq_nonneg _) h₂ h₀)
theorem L80_m58 (b : ℕ) (H : Fam n) (e : Block n) (he : e ∈ free H Finset.univ) :
    localTheta b H e ≤ ((n-2).choose (b-2):ℝ) * (2*(2:ℝ)^(-d b)) := by
  let A := (ordinary b H).filter fun U => e ∈ free H U
  have hm (U : Block n) (hu : U ∈ A) :
      U.card = b ∧ e ⊆ U ∧ (pairs U ∩ inside H).card ≤ 1 := by
    obtain ⟨ho,hf⟩ := Finset.mem_filter.mp hu
    obtain ⟨ht,hx⟩ := Finset.mem_sdiff.mp ho
    refine ⟨(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2,
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hf).1).1,?_⟩
    by_contra! h
    exact hx (Finset.mem_filter.mpr ⟨ht,h⟩)
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  have hs : A.card ≤ ((Finset.univ \ e).powersetCard (b-2)).card := by
    apply Finset.card_le_card_of_injOn (fun U => U \ e)
    · intro U hU
      apply Finset.mem_powersetCard.mpr
      refine ⟨fun i hi => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩,?_⟩
      rw [Finset.card_sdiff_of_subset (hm U hU).2.1, hc, (hm U hU).1]
    · intro U hU V hV huv
      have h' := congrArg (fun S : Block n => S ∪ e) huv
      simpa only [Finset.sdiff_union_of_subset (hm U hU).2.1,
        Finset.sdiff_union_of_subset (hm V hV).2.1] using h'
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ e),
    Finset.card_univ, Fintype.card_fin, hc] at hs
  have hv (U : Block n) (hU : U ∈ A) : fair (free H U) ≤ 2*(2:ℝ)^(-d b) := by
    obtain ⟨hb,_,hi⟩ := hm U hU
    have h₁ := Finset.card_sdiff_add_card_inter (pairs U) (inside H)
    have h₂ : (pairs U).card = b.choose 2 := by rw [pairs,Finset.card_powersetCard,hb]
    have h₃ : (b.choose 2:ℝ) ≤ ((free H U).card:ℝ)+1 := by
      have ht : b.choose 2 ≤ (free H U).card + 1 := by unfold free; omega
      exact_mod_cast ht
    calc
      _ = (2:ℝ)^(-((free H U).card:ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast, fair, pwr, one_div]
      _ ≤ (2:ℝ)^((1:ℝ)+ -d b) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by unfold d; linarith only [h₃])
      _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  have hsum := Finset.sum_le_card_nsmul A (fun U => fair (free H U)) _ hv
  rw [nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
theorem L80_m59 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (e : Block n) (he : e ∈ free H Finset.univ) :
    localTheta b H e ≤ 2*theta n b := by
  have hb := (L80_m46 hn h).1
  have h₀ := L80_m58 b H e he
  have hm : (n.choose b:ℝ) * (b.choose 2:ℝ) =
      (n.choose 2:ℝ)*((n-2).choose (b-2):ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) (show 2 ≤ b by omega))
  have hp := (L80_m47 hn n (by omega)).2
  refine h₀.trans ?_
  unfold theta
  rw [← mul_div_assoc, le_div_iff₀ hp]
  unfold nu d
  calc
    _ = 2 * ((n.choose 2:ℝ)*((n-2).choose (b-2):ℝ)) * (2:ℝ)^(-(b.choose 2:ℝ)) := by ring
    _ ≤ _ := by rw [← hm]; exact le_of_eq (by ring)
theorem L80_m60 (hn : cutoff ≤ n) (h : Dense n b y) :
    0 ≤ theta n b ∧ theta n b ≤ powN n (-489/1000) := by
  have h₀ := L80_m47 hn n (by omega)
  have h₁ := (L80_m46 hn h).2.1
  have h₂ : d b ≤ 2*(L n)^2 := by
    rw [d, Nat.cast_choose_two]
    linarith only [sq_le_sq' (by linarith only [h₁,Nat.cast_nonneg (α := ℝ) b] : -(2*L n) ≤ (b:ℝ)) h₁, Nat.cast_nonneg (α := ℝ) b]
  have h₃ : 0 ≤ d b := Nat.cast_nonneg _
  have h₄ : 0 ≤ nu n b := by unfold nu; positivity
  have hn' := (L80_m41 hn).1
  refine ⟨div_nonneg (mul_nonneg h₄ h₃) h₀.2.le, ?_⟩
  unfold theta
  rw [div_le_iff₀ h₀.2]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀.1
    (show 0 ≤ powN n (-489/1000) by unfold powN; positivity))
  rw [h.2.1]
  have hv := L80_m44 hn (x := 1+y) (y := -489/1000+2)
    (show 8*(L n)^2 ≤ 10^8*(L n)^2 by linarith only [sq_nonneg (L n)]) (by linarith only [h.2.2.2])
  rw [← L80_m43 hn' (-489/1000) 2, show powN n 2 = (n:ℝ)^2 from Real.rpow_two _] at hv
  have hp : 0 ≤ powN n (1+y) := by unfold powN; positivity
  linarith only [hv, mul_le_mul_of_nonneg_left h₂ hp]
theorem L80_m61 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (e : Block n) (he : e ∈ free H Finset.univ) :
    penalty b H e ≤ 3*powN n (-489/1000) := by
  obtain ⟨ht,hb⟩ := L80_m60 hn h
  have h₁ := L80_m59 hn h H e he
  have h₂ : 0 ≤ localTheta b H e := by
    unfold localTheta
    exact Finset.sum_nonneg fun _ _ => by unfold fair pwr; positivity
  have h₃ : 1 ≤ d b := by
    have hc := (L80_m46 hn h).1
    have hh := Nat.choose_pos (show 2 ≤ b by omega)
    unfold d
    exact_mod_cast (show 1 ≤ b.choose 2 from hh)
  have h₄ : powN n (-489/1000) ≤ 1 := by
    calc
      _ ≤ (n:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le (L80_m41 hn).1.le (by norm_num)
      _ = _ := Real.rpow_zero _
  have h₅ := mul_nonneg h₂ (mul_nonneg (sub_nonneg.mpr h₃) ht)
  have h₆ := mul_nonneg ht (sub_nonneg.mpr (hb.trans h₄))
  unfold penalty
  linarith only [h₁,h₅,h₆,ht,hb]
theorem L80_m62 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r) :
    let w := edgesIn (b-1) r / d M
    0 ≤ w ∧ w ≤ powN n (-999/1000) ∧ 4*w ≤ (L n)^6/n := by
  intro w
  obtain ⟨h₀,hN⟩ := L80_m47 hn M u.params.1
  obtain ⟨_,hf,hf'⟩ := L80_m48 hn h u
  obtain ⟨h₁,h₂,h₃⟩ := L80_m41 hn
  have hp : 0 < (n:ℝ) := by linarith
  have hw : w ≤ 8*(L n)^2/n := by
    dsimp only [w]
    rw [div_le_div_iff₀ hN hp]
    have h₄ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 8*(L n)^2 by positivity)
    linarith only [h₄, mul_le_mul_of_nonneg_right hf' hp.le]
  refine ⟨div_nonneg hf hN.le, hw.trans ?_, ?_⟩
  · rw [div_le_iff₀ hp]
    have ha : powN n (-999/1000) * n = powN n (1/1000) := by
      have ha' := L80_m43 h₁ (-999/1000) 1
      rw [show powN n 1 = n from Real.rpow_one _,
        show (-999:ℝ)/1000 + 1 = 1/1000 by norm_num] at ha'
      exact ha'
    rw [ha]
    linarith only [h₃,sq_nonneg (L n)]
  · have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : 10 ≤ L n) 4
    have h₅ : 32*(L n)^2 ≤ (L n)^6 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (L n)^4 by linarith)
        (sq_nonneg (L n))]
    refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [h₅]
theorem L80_m63 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r) :
    let ξ := -edgesIn (b-1) r / d M
    ξ ≤ 0 ∧ 3*powN n (-489/1000) + powN n (-9/10) + 2*powN n (-489/1000) -
      2*ξ ≤ powN n (-45/100) ∧ -4*ξ*powN n (55/100) ≤ eps n/10 ∧
      2*|2*ξ| ≤ (L n)^6/n := by
  intro ξ
  obtain ⟨hw,h₁,h₂⟩ := L80_m62 hn h u
  have he : ξ = -(edgesIn (b-1) r / d M) := neg_div _ _
  have hξ : ξ ≤ 0 := by rw [he]; linarith
  have hξ' : -ξ ≤ powN n (-999/1000) := by rw [he,neg_neg]; exact h₁
  obtain ⟨h₃,h₄,_⟩ := L80_m41 hn
  have ht : 8 ≤ 10^8*(L n)^2 := by nlinarith only [h₄]
  refine ⟨hξ,?_,?_,?_⟩
  · have h₅ : powN n (-9/10) ≤ powN n (-489/1000) :=
      Real.rpow_le_rpow_of_exponent_le h₃.le (by norm_num)
    have h₆ : powN n (-999/1000) ≤ powN n (-489/1000) :=
      Real.rpow_le_rpow_of_exponent_le h₃.le (by norm_num)
    have h₇ := L80_m44 hn (x := -489/1000) (y := -45/100) ht (by norm_num)
    linarith only [h₅,h₆,h₇,hξ']
  · have h₅ := mul_le_mul_of_nonneg_right hξ'
      (show 0 ≤ powN n (55/100) by unfold powN; positivity)
    rw [L80_m43 h₃] at h₅
    have h₆ := L80_m44 hn (x := -999/1000+55/100) (y := -1/1000)
      (show 4 ≤ 10^8*(L n)^2 by linarith) (by norm_num)
    linarith only [h₅,h₆,L80_m56 hn (x := -1/1000) le_rfl]
  · rw [abs_of_nonpos (by linarith : 2*ξ ≤ 0)]
    linarith only [he,h₂]
theorem L80_m64 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (ht : bitTilt b H) (ha : Normal b H M K r)
    (hf : Forcing b H M K r) (hy : 46/100 < y) :
    (denseTrial b k y H M K r).Far (fibers b H) := by
  have hc := (L80_m46 hn h).1
  have hN := (L80_m47 hn M u.params.1).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := L80_m63 hn h u
  have hp : 0 ≤ powN n (-489/1000) := by unfold powN; positivity
  exact L80_m42 u ht ha hf hy hc hN (3*powN n (-489/1000)) (by positivity) (L80_m61 hn h H)
    ⟨h₁, by linarith only [h₂,hp], h₃, L80_m57 hn h hm u hy, h₄⟩
theorem L80_m65 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    let V := nu M (b-1)
    let B := (r (b-1) : ℝ)
    let q := B/V
    let f := edgesIn (b-1) r
    let a := 2*(q*V*d (b-1)-f)/d M
    0 < V ∧ 0 ≤ q ∧ q ≤ powN n (-817/1000) ∧ q*V = B ∧
      q^2*V-2*q*B+B^2/V ≤ eps n/10 ∧ 2*|a| ≤ (L n)^6/n ∧ -powN n (-998/1000) ≤ 2*a ∧ a ≤ 0 := by
  intro V B q f a
  have hn' := (L80_m41 hn).1
  have h₁ := (L80_m55 hn h hm u).1
  have hV : 0 < V := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith : 0 < (n:ℝ)) _) h₁
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hV.le
  have he : q*V = B := div_mul_cancel₀ B hV.ne'
  have hB := (L80_m48 hn h u).1
  refine ⟨hV,hq,?_,he,?_,?_⟩
  · apply (div_le_iff₀ hV).mpr
    refine hB.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ powN n (-817/1000) by unfold powN; positivity)))
    rw [L80_m43 hn']
    calc
      _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn'.le (by norm_num)
  · have hh : q^2*V-2*q*B+B^2/V = 0 := by
      dsimp only [q]
      field_simp
      ring
    rw [hh]
    exact div_nonneg (div_nonneg (L11 n) (by norm_num)) (by norm_num)
  · have hc := (L80_m46 hn h).1
    have hs : B*d (b-1) ≤ f := Finset.single_le_sum
      (f := fun i => (r i:ℝ)*d i) (fun _ _ => by unfold d; positivity)
      (Finset.mem_Icc.mpr ⟨by omega,le_refl _⟩)
    have hp : 0 ≤ B*d (b-1) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hN := (L80_m47 hn M u.params.1).2
    have hh : a ≤ 0 := by
      dsimp only [a]
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
    have hl : 2*(-a) ≤ 4*(f/d M) := by
      dsimp only [a]
      rw [he,← neg_div,← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hp]) hN.le
    have hu : 4*(f/d M) ≤ powN n (-998/1000) :=
      (mul_le_mul_of_nonneg_left (L80_m62 hn h u).2.1 (by norm_num : (0:ℝ) ≤ 4)).trans
        (L80_m50 hn (by norm_num) (by norm_num))
    rw [abs_of_nonpos hh]
    exact ⟨hl.trans (L80_m62 hn h u).2.2, by linarith only [hl,hu], hh⟩
theorem L80_m66 {α : Type} [Fintype α] (p : α → ℝ) (A : Finset α → Prop) :
    probBits p A = ∑ R ∈ (Finset.univ : Finset α).powerset,
      (∏ i : α, if i ∈ R then p i else 1-p i) * (if A R then 1 else 0) := by
  have he : (Finset.univ : Finset α).powerset = Finset.univ := by
    ext R
    simp
  rw [he, probBits, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro R _
  have h₁ : (Finset.univ : Finset α).filter (fun i => i ∈ R) = R := by ext; simp
  have h₂ : (Finset.univ : Finset α).filter (fun i => i ∉ R) = Finset.univ \ R := by ext; simp
  rw [Finset.prod_ite, h₁, h₂]
  by_cases h : A R <;> simp [h, allOn]
theorem L80_m67 {α : Type} [Fintype α] (p : α → ℝ) (U : Finset α)
    (A : Finset α → Prop) :
    probBits p (fun R => U ⊆ R ∧ A R) =
      allOn p U * probBits p (fun R => A (R ∪ U)) := by
  rw [L80_m66, L80_m66]
  refine Eq.trans ?_ (L80_m2 p _ U (Finset.subset_univ _) (fun R => if A R then 1 else 0))
  refine Finset.sum_congr rfl ?_
  intro R _
  by_cases h : U ⊆ R <;> by_cases h' : A R <;> simp [h,h']
theorem L80_m68 {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A : Finset α → Prop) : 0 ≤ probBits p A := by
  rw [L80_m66]
  refine Finset.sum_nonneg fun R _ => mul_nonneg (Finset.prod_nonneg ?_) ?_
  · intro i _
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2.le
  · split <;> norm_num
theorem L80_m69 {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A B : Finset α → Prop)
    (h : ∀ R, A R → B R) : probBits p A ≤ probBits p B := by
  unfold probBits
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro R hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h R (Finset.mem_filter.mp hR).2⟩
  · intro R _ _
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (hp i).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2.le)
theorem L80_m70 {α : Type} [Fintype α] (p : α → ℝ)
    (A B : Finset α → Prop) (h : ∀ R, B R → A R) :
    probBits p A - probBits p B = probBits p (fun R => A R ∧ ¬B R) := by
  rw [L80_m66, L80_m66, L80_m66, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro R _
  by_cases hb : B R
  · simp [h R hb,hb]
  · simp [hb]
theorem L80_m71 {α β : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A : Finset α → Prop) (S : Finset β)
    (B : β → Finset α → Prop) (h : ∀ R, A R → ∃ j ∈ S, B j R) :
    probBits p A ≤ ∑ j ∈ S, probBits p (B j) := by
  simp only [L80_m66]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_le_sum ?_
  intro R _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left
  · by_cases hR : A R
    · obtain ⟨j,hj,hb⟩ := h R hR
      rw [if_pos hR]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => if B j R then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hj)
      simp [hb]
    · rw [if_neg hR]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · apply Finset.prod_nonneg
    intro i _
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2.le
theorem L80_m72 {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A : Finset α → Prop)
    (ha : ∀ R S, R ⊆ S → A S → A R) (U : Finset α) :
    probBits p (fun R => U ⊆ R ∧ A R) ≤ allOn p U * probBits p A := by
  rw [L80_m67]
  exact mul_le_mul_of_nonneg_left
    (L80_m69 p hp _ _ fun R => ha R (R ∪ U) Finset.subset_union_left)
    (Finset.prod_nonneg fun i _ => (hp i).1)
theorem L80_m73 {α : Type} (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    (U : Finset α) : 0 ≤ allOn p U ∧ allOn p U ≤ 1 := by
  refine ⟨Finset.prod_nonneg (fun i _ => (hp i).1),?_⟩
  unfold allOn
  calc
    _ ≤ ∏ _ ∈ U, (1:ℝ) :=
      Finset.prod_le_prod (fun i _ => (hp i).1) (fun i _ => (hp i).2.le)
    _ = 1 := by simp
theorem L80_m74 {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A : Finset α → Prop)
    (ha : ∀ R S, R ⊆ S → A S → A R) (U V : Finset α)
    (hi : ∀ R K, K ⊆ U → (A (R ∪ K) ↔ A R)) :
    probBits p (fun R => V \ U ⊆ R ∧ A R ∧ ¬V ⊆ R) ≤
      (allOn p (V \ U) - allOn p V) * probBits p A := by
  let B := fun R => V \ U ⊆ R ∧ A R
  let C := fun R => V ⊆ R ∧ A R
  have hcb (R) (h : C R) : B R := ⟨Finset.sdiff_subset.trans h.1,h.2⟩
  have hB : (fun R => V \ U ⊆ R ∧ A R ∧ ¬V ⊆ R) = (fun R => B R ∧ ¬C R) := by
    funext R
    apply propext
    unfold B C
    tauto
  have he : (fun R => A (R ∪ V)) = (fun R => A (R ∪ (V \ U))) := by
    funext R
    apply propext
    simpa only [Finset.union_assoc,Finset.sdiff_union_inter] using
      hi (R ∪ (V \ U)) (V ∩ U) Finset.inter_subset_right
  have h : allOn p V ≤ allOn p (V \ U) := by
    have hd : Disjoint (V \ U) (V ∩ U) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.sdiff_disjoint
    have ht := mul_le_of_le_one_right (L80_m73 p hp (V \ U)).1 (L80_m73 p hp (V ∩ U)).2
    simpa only [allOn,← Finset.prod_union hd,Finset.sdiff_union_inter] using ht
  rw [hB,← L80_m70 p B C hcb]
  unfold B C
  rw [L80_m67,L80_m67,he,← sub_mul]
  exact mul_le_mul_of_nonneg_left
    (L80_m69 p hp _ _ fun R => ha _ _ Finset.subset_union_left) (sub_nonneg.mpr h)
theorem L80_m75 (c d f w r s : ℝ) (hd : c ≤ d)
    (hf : 0 ≤ f) (hfc : f ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : d-f ≤ (r+s)*d) (h₂ : c-f ≤ (w+s)*d) :
    c-f ≤ (w + (r^2+3*s))*c := by
  let t := min 1 (r+s)
  have ht : 0 ≤ t := le_min zero_le_one (add_nonneg hr hs)
  have he : t ≤ 1 := min_le_left _ _
  have hu : t ≤ r+s := min_le_right _ _
  have hc := hf.trans hfc
  have h₃ : d-f ≤ t*d := by
    unfold t
    rw [min_def]
    split
    · rw [one_mul]; exact sub_le_self _ hf
    · exact h₁
  have h₄ : c-f ≤ t*c := by
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)]
  have h₅ : t^2 ≤ r^2+2*s := by
    linarith only [sq_nonneg (r-t),mul_le_mul_of_nonneg_left hu ht,
      mul_le_of_le_one_left hs he]
  have h₆ : (d-c)*(c-f) ≤ (r^2+2*s)*(d*c) := by
    refine (mul_le_mul ((sub_le_sub_left hfc d).trans h₃) h₄ (sub_nonneg.mpr hfc)
      (mul_nonneg ht (hc.trans hd))).trans ?_
    rw [mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_right h₅ (mul_nonneg (hc.trans hd) hc)
  rcases (hc.trans hd).eq_or_lt with h|h
  · rw [show c = 0 from le_antisymm (hd.trans h.ge) hc,mul_zero]
    exact sub_nonpos.mpr hf
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [h₆,mul_le_mul_of_nonneg_right h₂ hc]
theorem L80_m76 {α β : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A B : Finset α → Prop)
    (ha : ∀ R S, R ⊆ S → A S → A R) (hb : ∀ R, B R → A R)
    (N : Finset β) (E : β → Finset α)
    (hit : ∀ R, A R → ¬ B R → ∃ j ∈ N, E j ⊆ R) :
    probBits p A - probBits p B ≤ (∑ j ∈ N, allOn p (E j)) * probBits p A := by
  rw [L80_m70 p A B hb, Finset.sum_mul]
  refine (L80_m71 p hp _ N (fun j R => E j ⊆ R ∧ A R) ?_).trans ?_
  · intro R hr
    obtain ⟨j,hj,he⟩ := hit R hr.1 hr.2
    exact ⟨j,hj,he,hr.1⟩
  · exact Finset.sum_le_sum fun j _ => L80_m72 p hp A ha (E j)
def L80_m77 {α β : Type} (S : Finset β) (E : β → Finset α) (R : Finset α) :=
  ∀ i ∈ S, ¬E i ⊆ R
theorem L80_m78 {α : Type} [Fintype α] [d₁ : DecidableEq α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) {β : Type} [d₂ : DecidableEq β] (S : Finset β) (E : β → Finset α)
    (U : Finset α) (D : Finset β) (hsub : D ⊆ S)
    (hD : ∀ i ∈ D, ¬ Disjoint (E i) U) :
    let N := S.filter fun i => ¬Disjoint (E i) U
    let q := fun i => allOn p (E i \ U)
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ N \ D, q i
    let cov := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
    probBits p (fun R => L80_m77 S E R ∧ ¬U ⊆ R) ≤
      Real.exp (-allOn p U + cov + allOn p U * (r^2+3*s)) * probBits p (L80_m77 S E) := by
  have h₁ : d₁ = (fun x y => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  have h₂ : d₂ = (fun x y => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst d₁ d₂
  intro N q r s cov
  let C := L80_m77 S E
  let F := fun R => C (R ∪ U)
  let A := fun R => ∀ i ∈ S, Disjoint (E i) U → ¬ E i ⊆ R
  let w := ∑ i ∈ D, (q i - allOn p (E i))
  have hsD : D ⊆ N := fun i hi => Finset.mem_filter.mpr ⟨hsub hi,hD i hi⟩
  have hc (R S : Finset α) (h : R ⊆ S) (h' : C S) : C R :=
    fun i hi hv => h' i hi (fun _ hx => h (hv hx))
  have ha (R S : Finset α) (h : R ⊆ S) (h' : A S) : A R :=
    fun i hh hd hi => h' i hh hd (fun _ hx => h (hi hx))
  have hca (R) (h : C R) : A R := fun i hi _ => h i hi
  have hfc (R) (h : F R) : C R := hc R _ Finset.subset_union_left h
  have hi (R K : Finset α) (hk : K ⊆ U) : A (R ∪ K) ↔ A R := by
    refine ⟨ha R (R ∪ K) Finset.subset_union_left, ?_⟩
    intro h i hh hd hs
    apply h i hh hd
    intro e he'
    exact (Finset.mem_union.mp (hs he')).resolve_right
      fun hx => Finset.disjoint_left.mp hd he' (hk hx)
  have hit (R) (hr : A R) (hf : ¬F R) : ∃ j ∈ N, E j \ U ⊆ R := by
    have hh : ∃ j ∈ S, E j ⊆ R ∪ U := by
      by_contra! h
      exact hf h
    obtain ⟨j,hS,hj⟩ := hh
    have hd : ¬Disjoint (E j) U := by
      intro hd
      apply hr j hS hd
      exact fun _ he => (Finset.mem_union.mp (hj he)).resolve_right (Finset.disjoint_left.mp hd he)
    refine ⟨j,Finset.mem_filter.mpr ⟨hS,hd⟩,?_⟩
    exact fun _ he => (Finset.mem_union.mp (hj (Finset.mem_sdiff.mp he).1)).resolve_right
      (Finset.mem_sdiff.mp he).2
  have h₁ : probBits p A - probBits p F ≤ (r+s)*probBits p A := by
    rw [show r+s = ∑ i ∈ N, q i by rw [add_comm]; exact Finset.sum_sdiff hsD]
    exact L80_m76 p hp A F ha (fun R h => hca R (hfc R h)) N (fun i => E i \ U) hit
  have h₃ : probBits p C - probBits p F ≤ (w+s)*probBits p A := by
    rw [L80_m70 p C F hfc]
    let B := fun i R => E i \ U ⊆ R ∧ A R ∧ ¬E i ⊆ R
    have hh : ∀ R, C R ∧ ¬F R → ∃ j ∈ N, B j R := by
      rintro R ⟨h,h'⟩
      obtain ⟨j,hj,hs⟩ := hit R (hca R h) h'
      exact ⟨j,hj,hs,hca R h,h j (Finset.mem_filter.mp hj).1⟩
    refine (L80_m71 p hp _ N B hh).trans ?_
    calc
      _ ≤ (∑ i ∈ N, (q i - allOn p (E i))) * probBits p A := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => L80_m74 p hp A ha U (E i) hi
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (L80_m68 p hp A)
        have hh' : (∑ i ∈ N \ D, (q i - allOn p (E i))) ≤ s :=
          Finset.sum_le_sum fun i _ => sub_le_self _ (L80_m73 p hp _).1
        rw [← Finset.sum_sdiff (f := fun i => q i - allOn p (E i)) hsD, add_comm]
        exact add_le_add le_rfl hh'
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => (L80_m73 p hp _).1
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (L80_m73 p hp _).1
  have hb := L80_m75 (probBits p C) (probBits p A) (probBits p F) w r s
    (L80_m69 p hp C A hca) (L80_m68 p hp F) (L80_m69 p hp F C hfc) hr hs h₁ h₃
  have hv : cov = allOn p U * w := by
    dsimp only [cov,w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_sub]
    have hu : U ∪ E i = U ∪ (E i \ U) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    dsimp only [q,allOn]
    rw [hu, Finset.prod_union Finset.disjoint_sdiff]
  change probBits p (fun R => C R ∧ ¬U ⊆ R) ≤ _ * probBits p C
  have he : (fun R => C R ∧ ¬U ⊆ R) = (fun R => C R ∧ ¬(U ⊆ R ∧ C R)) := by
    funext R
    exact propext (by tauto)
  rw [he, ← L80_m70 p C _ (fun _ h => h.2),L80_m67,hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (L80_m68 p hp C))
  change probBits p C - allOn p U * probBits p F ≤ _
  linarith only [mul_le_mul_of_nonneg_left hb (L80_m73 p hp U).1]
theorem L80_m79 {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (A : Finset α → Prop)
    (ha : ∀ R S, R ⊆ S → A S → A R) (U : Finset α) (hu : allOn p U ≤ 1/2) :
    Real.exp (-allOn p U - 2*(allOn p U)^2) * probBits p A ≤
      probBits p (fun R => A R ∧ ¬U ⊆ R) := by
  have h₀ := (L80_m73 p hp U).1
  have h₁ : Real.exp (-allOn p U - 2*(allOn p U)^2) ≤ 1-allOn p U := by
    have hx : 0 < 1-allOn p U := by linarith
    rw [← Real.le_log_iff_exp_le hx]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv, ← one_div] at h
    have h' : 1 / (1-allOn p U) ≤ 1 + allOn p U + 2*(allOn p U)^2 := by
      rw [div_le_iff₀ hx]
      nlinarith only [mul_nonneg (sq_nonneg (allOn p U))
        (show 0 ≤ 1-2*allOn p U by linarith)]
    linarith only [h,h']
  have he : (fun R => A R ∧ ¬U ⊆ R) = (fun R => A R ∧ ¬(U ⊆ R ∧ A R)) := by
    funext R
    apply propext
    tauto
  rw [he, ← L80_m70 p A _ (fun _ h => h.2)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (L80_m68 p hp A)
  linarith only [h₂,L80_m72 p hp A ha U]
theorem L80_m80 {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → ℝ) (A : α → Finset α → Prop)
    (ha : ∀ i R T, (∀ e ∈ s, e ∈ R ↔ e ∈ T) → (A i R ↔ A i T))
    (D : Finset α) (hd : Disjoint D s) (z : Finset α → ℝ)
    (hz : ∀ R T, (∀ e ∈ s, e ∈ R ↔ e ∈ T) → z R = z T) :
    (∑ R ∈ (D ∪ s).powerset, (∏ i ∈ D ∪ s, if i ∈ R then p i else 1-p i) *
      (if ∀ j ∈ D, j ∈ R → ¬A j R then z R else 0)) =
    (∑ R ∈ s.powerset, (∏ i ∈ s, if i ∈ R then p i else 1-p i) *
      (z R * ∏ j ∈ D, if A j R then 1-p j else 1)) := by
  induction D using Finset.induction_on generalizing z with
  | empty => simp
  | @insert i D hi ih =>
    obtain ⟨his,hd'⟩ := Finset.disjoint_insert_left.mp hd
    have hi' : i ∉ D ∪ s := by simp [hi,his]
    let f := fun R => z R * (if A i R then 1-p i else 1)
    have hf (R T : Finset α) (h : ∀ e ∈ s, e ∈ R ↔ e ∈ T) := show f R = f T by simp only [f,hz R T h,ha i R T h]
    refine Eq.trans ?_ ((ih hd' f hf).trans (by simp only [f,Finset.prod_insert hi,mul_assoc]))
    rw [Finset.insert_union, Finset.sum_powerset_insert hi', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro R hr
    have hin : i ∉ R := fun h' => hi' (Finset.mem_powerset.mp hr h')
    have he (e) (h : e ∈ D ∪ s) : e ∈ insert i R ↔ e ∈ R := by
      have hne : e ≠ i := by rintro rfl; contradiction
      simp [hne]
    have hs := fun e (h : e ∈ s) => he e (Finset.mem_union.mpr (.inr h))
    have hprod :
        (∏ e ∈ D ∪ s, if e ∈ insert i R then p e else 1-p e) =
          ∏ e ∈ D ∪ s, if e ∈ R then p e else 1-p e :=
      Finset.prod_congr rfl fun e h => by simp only [he e h]
    let C := ∀ j ∈ D, j ∈ R → ¬A j R
    have hh : (∀ j ∈ D, j ∈ insert i R → ¬A j (insert i R)) ↔ C := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [he j (Finset.mem_union.mpr (.inl hj)),ha j _ _ hs]
    rw [Finset.prod_insert hi',Finset.prod_insert hi',hprod,hz _ _ hs,
      if_pos (Finset.mem_insert_self i R),if_neg hin]
    simp only [Finset.forall_mem_insert,hin,IsEmpty.forall_iff,Finset.mem_insert_self,
      true_implies,true_and,hh,ha i _ _ hs]
    by_cases h : A i R <;> simp only [C,f,h,not_true_eq_false,not_false_eq_true,
      true_and,false_and,if_false,if_true] <;> split_ifs <;> ring
theorem L80_m81 {α : Type} [Fintype α] [DecidableEq α] (s S : Finset α)
    (p p' : α → ℝ) (hp : ∀ e ∈ s, p e = p' e)
    (A : α → Finset α → Prop) (C : Finset α → Prop) (t : α → ℝ)
    (hS : Disjoint S s) (hmark : ∀ i ∈ S, p' i = 1-Real.exp (-t i))
    (hc : ∀ R T, (∀ e ∈ s, e ∈ R ↔ e ∈ T) → (C R ↔ C T))
    (ha : ∀ i ∈ S, ∀ R T, (∀ e ∈ s, e ∈ R ↔ e ∈ T) → (A i R ↔ A i T)) :
    (∑ R ∈ s.powerset, (∏ i ∈ s, if i ∈ R then p i else 1-p i) *
      (if C R then Real.exp (-(∑ i ∈ S with A i R, t i)) else 0)) =
    probBits p' (fun R => C R ∧ ∀ i ∈ S, i ∈ R → ¬A i R) := by
  let B := fun i R => i ∈ S ∧ A i R
  let z := fun R => if C R then (1:ℝ) else 0
  let D := Finset.univ \ s
  have hs : S ⊆ D := fun _ h => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,Finset.disjoint_left.mp hS h⟩
  have hb (i R T) h := show B i R ↔ B i T from
    ⟨fun he => ⟨he.1,(ha i he.1 R T h).mp he.2⟩,fun he => ⟨he.1,(ha i he.1 R T h).mpr he.2⟩⟩
  have hm := L80_m80 s p' B hb D Finset.sdiff_disjoint z
    (fun R T h => by simp only [z,hc R T h])
  rw [show D ∪ s = Finset.univ from Finset.sdiff_union_of_subset (Finset.subset_univ _)] at hm
  rw [L80_m66]
  refine Eq.trans ?_ (hm.symm.trans ?_) <;> refine Finset.sum_congr rfl ?_ <;> intro R _
  · have he : @Finset.filter α (fun i => B i R) (fun _ => Classical.propDecidable _) D = S.filter (fun i => A i R) := by
      ext i
      simp only [B,Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hs h.1,h⟩⟩
    have hx : (∏ j ∈ D, @ite ℝ (B j R) (Classical.propDecidable _) (1-p' j) 1) =
        Real.exp (-(∑ i ∈ S with A i R, t i)) := by
      have fold (F : α → Prop) :
          (∏ j ∈ D, if F j then 1-p' j else 1) = ∏ j ∈ D with F j, (1-p' j) := by
        rw [Finset.prod_filter]
      rw [fold (fun j => B j R),← he,← Finset.sum_neg_distrib,Real.exp_sum]
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [he] at hi
      rw [hmark i (Finset.mem_filter.mp hi).1]; ring
    rw [hx]
    congr 1
    · exact Finset.prod_congr rfl fun e h => by rw [hp e h]
    · by_cases h : C R <;> simp [z,h]
  · have he : (∀ i ∈ D, i ∈ R → ¬B i R) ↔ (∀ i ∈ S, i ∈ R → ¬A i R) :=
      ⟨fun h i hi hR hi' => h i (hs hi) hR ⟨hi,hi'⟩,fun h i _ hR hg => h i hg.1 hR hg.2⟩
    simp only [he]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ R <;> simp [h]
    · by_cases h : C R <;> simp [z,h]
theorem L80_m82 (R T : Fam n) (A : Block n → Prop) (q : ℝ) :
    (∑ i ∈ R ∪ T with A i, q*((if i ∈ R then (1:ℝ) else 0) +
      (if i ∈ T then (1:ℝ) else 0))) = q*(num R A + num T A) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
  have hr : ((R ∪ T).filter A) ∩ R = R.filter A := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
    tauto
  have ht : ((R ∪ T).filter A) ∩ T = T.filter A := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
    tauto
  simp only [hr, ht, num, Finset.sum_const, nsmul_eq_mul, mul_one]
theorem L80_m83 (H W : Fam n) (U : Block n) (Z Z' : Fam n)
    (hz : ∀ e ∈ pairs (Finset.univ : Block n), e ∈ Z ↔ e ∈ Z') :
    (free H U ⊆ Z ∪ W ↔ free H U ⊆ Z' ∪ W) ∧
    (pairs U ⊆ Z ∪ W ∪ inside H ↔ pairs U ⊆ Z' ∪ W ∪ inside H) := by
  have h (e) (he : e ∈ pairs U) : e ∈ Z ↔ e ∈ Z' :=
    hz e (Finset.powersetCard_mono (Finset.subset_univ U) he)
  constructor
  · have h₁ (e) (he : e ∈ free H U) : e ∈ Z ∪ W ↔ e ∈ Z' ∪ W := by
      simp only [Finset.mem_union, h e (Finset.mem_sdiff.mp he).1]
    exact ⟨fun ha e he => (h₁ e he).mp (ha he),fun ha e he => (h₁ e he).mpr (ha he)⟩
  · have h₂ (e) (he : e ∈ pairs U) : e ∈ Z ∪ W ∪ inside H ↔ e ∈ Z' ∪ W ∪ inside H := by
      simp only [Finset.mem_union,h e he]
    exact ⟨fun ha e he => (h₂ e he).mp (ha he),fun ha e he => (h₂ e he).mpr (ha he)⟩
theorem L80_m84 (b : ℕ) (H W : Fam n) (R T : Block n)
    (p : Block n → ℝ) (q : ℝ) (hc : b-1 ≠ 2) :
    let X := clean (b-1) H R
    let Y := clean (b-1) H T
    let S := X ∪ Y
    let A := fun i Z => pairs i ⊆ Z ∪ W ∪ inside H
    let C := fun Z => ∀ V ∈ tests b H, ¬free H V ⊆ Z ∪ W
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let p' := fun i => if i ∈ S then 1-Real.exp (-t i) else p i
    (∑ G ∈ allG n with C (absent G Finset.univ), likelihood p G *
      Real.exp (-q * (num X (fun i => A i (absent G Finset.univ)) +
        num Y (fun i => A i (absent G Finset.univ))))) =
      probBits p' (fun Z => C Z ∧ ∀ i ∈ S, i ∈ Z → ¬A i Z) := by
  intro X Y S A C t p'
  let s := pairs (Finset.univ : Block n)
  have hS : Disjoint S s := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    have he := (Finset.mem_powersetCard.mp hi').2
    rcases Finset.mem_union.mp hi with h | h <;>
      exact hc (((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2).symm.trans he)
  have hp (i) (hi : i ∈ s) : p i = p' i :=
    (if_neg (fun h => Finset.disjoint_left.mp hS h hi)).symm
  have hm (i) (hi : i ∈ S) : p' i = 1-Real.exp (-t i) := if_pos hi
  have ha (Z Z' : Fam n) (hz : ∀ e ∈ s, e ∈ Z ↔ e ∈ Z') : C Z ↔ C Z' := by
    constructor
    · intro h i hi hs
      exact h i hi ((L80_m83 H W i Z Z' hz).1.mpr hs)
    · intro h i hi hs
      exact h i hi ((L80_m83 H W i Z Z' hz).1.mp hs)
  let z := fun Z => @ite ℝ (C Z) (Classical.propDecidable _) (Real.exp
    (-(∑ i ∈ @Finset.filter _ (fun i => A i Z) (fun _ => Classical.propDecidable _) S, t i))) 0
  have hz (Z : Fam n) :
      (∑ i ∈ @Finset.filter _ (fun i => A i Z) (fun _ => Classical.propDecidable _) S, t i) =
        q*(num X (fun i => A i Z)+num Y (fun i => A i Z)) :=
    L80_m82 X Y (fun i => A i Z) q
  rw [Finset.sum_filter]
  have h₀ := L80_m7 p z
  have h₁ := L80_m81 s S p p' hp A C t hS hm ha
    (fun i _ Z Z' h => (L80_m83 H W i Z Z' h).2)
  refine Eq.trans ?_ (h₀.trans h₁)
  refine Finset.sum_congr rfl ?_
  intro G _
  by_cases h : C (absent G Finset.univ) <;> simp only [z,hz,h,if_true,if_false,
    mul_zero,neg_mul]
theorem L80_m85 (b : ℕ) (H : Fam n) (p p' : Block n → ℝ)
    (hp : ∀ e ∈ pairs (Finset.univ : Block n), p e = p' e) :
    avoidMass b H ∅ p = probBits p' (fun Z => ∀ V ∈ tests b H, ¬free H V ⊆ Z) := by
  let C := fun Z : Fam n => ∀ V ∈ tests b H, ¬free H V ⊆ Z
  let s := pairs (Finset.univ : Block n)
  let z := fun Z => if C Z then (1:ℝ) else 0
  have hc (R T : Fam n) (h : ∀ e ∈ s, e ∈ R ↔ e ∈ T) : C R ↔ C T := by
    have he (i) : free H i ⊆ R ↔ free H i ⊆ T := by
      simpa only [Finset.union_empty] using (L80_m83 H ∅ i _ _ h).1
    simp only [C,he]
  have hm := L80_m81 s ∅ p p' hp (fun _ _ => False) C (fun _ => 0) (by simp) (by simp) hc (by simp)
  simp only [Finset.filter_empty,Finset.sum_empty,neg_zero, Real.exp_zero,
    Finset.notMem_empty,IsEmpty.forall_iff,forall_const,and_true] at hm
  refine Eq.trans ?_ ((L80_m7 p z).trans hm)
  rw [avoidMass,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro G _
  simp only [z,C,Finset.union_empty,mul_ite,mul_one,mul_zero]
theorem L80_m86 (hn : cutoff ≤ n) (h : Dense n b y) : b-1 ≠ 2 := by
  have := (L80_m45 hn h).1
  omega
theorem L80_m87 (S : Fam n) :
    fair S = ∏ _ ∈ S, (1/2:ℝ) := by
  rw [Finset.prod_const, fair, pwr, one_div, one_div, inv_pow]
theorem L80_m88 (p : Block n → ℝ) (U V : Fam n) :
    allOn p (U ∪ V) - allOn p U * allOn p V =
    allOn p (U ∪ V) * (1 - allOn p (U ∩ V)) := by
  rw [mul_sub, mul_one]
  unfold allOn
  rw [Finset.prod_union_inter]
theorem L80_m89 (x δ : ℝ) (h₁ : -δ ≤ x) (h₂ : x ≤ 0) (h₃ : δ ≤ 1) :
    let p := Real.exp x/(1+Real.exp x)
    0 ≤ 1-2*p ∧ 1-2*p ≤ (-x + δ^2)/2 := by
  intro p
  have he := Real.exp_le_one_iff.mpr h₂
  have hp := Real.exp_pos x
  have hlow := Real.add_one_le_exp x
  dsimp only [p]
  have h₄ : 0 < 1+Real.exp x := by positivity
  constructor
  · rw [← mul_div_assoc, sub_nonneg, div_le_iff₀ h₄]
    linarith only [he]
  · rw [← mul_div_assoc, sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ h₄]
    have hd : 0 ≤ δ := by linarith
    have h₅ := mul_le_mul_of_nonneg_right (show 0 ≤ Real.exp x-(x+1) by linarith)
      (show 0 ≤ -x+δ^2 by linarith [sq_nonneg δ])
    have h₆ := mul_nonneg (sq_nonneg δ) (show 0 ≤ 1+x by linarith)
    have h₇ := sq_le_sq' h₁ (show x ≤ δ by linarith)
    linarith only [h₅,h₆,h₇,hlow]
theorem L80_m90 {α : Type} (S : Finset α) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 - (∏ i ∈ S, p i) ≤ ∑ i ∈ S, (1-p i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h₁ := mul_le_mul_of_nonneg_left ih (hp i).1
    have h₂ := Finset.sum_nonneg (s := S) (f := fun i => 1 - p i)
      (fun j _ => sub_nonneg.mpr (hp j).2)
    have h₃ := mul_le_mul_of_nonneg_right (hp i).2 h₂
    linarith only [h₁,h₃]
theorem L80_m91 (x : Block n → ℝ) (δ : ℝ)
    (hx : ∀ i, -δ ≤ x i ∧ x i ≤ 0) (hd : δ ≤ 1) (S : Fam n) :
    let p := fun i => Real.exp (x i)/(1+Real.exp (x i))
    let u := pwr S.card * allOn p S
    0 ≤ u ∧ u ≤ 1 ∧ 1-u ≤ (-(∑ i ∈ S, x i) + S.card*δ^2)/2 := by
  intro p u
  have hp (i) : 0 ≤ 2*p i ∧ 2*p i ≤ 1 :=
    ⟨mul_nonneg (by norm_num) (L80_m14 (x i)).1.le,
      sub_nonneg.mp (L80_m89 (x i) δ (hx i).1 (hx i).2 hd).1⟩
  have hu : u = ∏ i ∈ S, (2*p i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    rfl
  rw [hu]
  refine ⟨Finset.prod_nonneg (fun i _ => (hp i).1),?_,?_⟩
  · calc
      _ ≤ ∏ _ ∈ S, (1:ℝ) := Finset.prod_le_prod (fun i _ => (hp i).1) (fun i _ => (hp i).2)
      _ = _ := by simp
  · refine (L80_m90 S _ hp).trans ?_
    calc
      _ ≤ ∑ i ∈ S, (-x i+δ^2)/2 := Finset.sum_le_sum
        fun i _ => (L80_m89 (x i) δ (hx i).1 (hx i).2 hd).2
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_const,nsmul_eq_mul]
theorem L80_m92 (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t ∧
      t-t^2/2-t^3/4 ≤ 1-Real.exp (-t) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
    by linarith only [Real.add_one_le_exp (-t)],?_⟩
  have h := Real.exp_bound (x := -t) (by rwa [abs_neg,abs_of_nonneg ht]) (n := 3) (by decide)
  rw [abs_neg, abs_of_nonneg ht] at h
  have h₁ := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h₁
  linarith only [h₁,pow_nonneg ht 3]
theorem L80_m93 (t m u g d δ : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hu : u ≤ 1)
    (hl : 1-u ≤ (-g+d*δ^2)/2) (hg : -d*δ ≤ g) (hd : 0 ≤ d) (hδ : 0 ≤ δ) :
    t*(1+m+g/2-d*δ^2-m*d*δ) - (1+m)*t^2/2 - t^3 ≤
      (1+m)*(1-Real.exp (-t))*u := by
  obtain ⟨_,ha,hb⟩ := L80_m92 t ht ht'
  have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left hl ht
  have h₃ : t-t^2/2-t^3/4-t*((-g+d*δ^2)/2) ≤ (1-Real.exp (-t))*u := by
    linarith only [h₁,h₂,hb]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+m by linarith)
  have h₅ := mul_le_mul_of_nonneg_left hg (mul_nonneg hm ht)
  have h₆ := mul_le_mul_of_nonneg_right hm' (mul_nonneg (mul_nonneg ht hd) (sq_nonneg δ))
  have h₇ := mul_le_mul_of_nonneg_right hm' (pow_nonneg ht 3)
  have h₈ := mul_nonneg (mul_nonneg hm ht) (mul_nonneg hd hδ)
  linarith only [h₄,h₅,h₆,h₇,h₈,pow_nonneg ht 3]
theorem L80_m94 (x : Block n → ℝ) (δ : ℝ) (hx : ∀ i, -δ ≤ x i ∧ x i ≤ 0)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (S W : Fam n) :
    let p := fun i => Real.exp (x i)/(1+Real.exp (x i))
    let m := ((S ∩ W).card : ℝ)
    let d := (S.card : ℝ)
    let g := ∑ i ∈ S, x i
    t*(1+m-2*m*(m-1)+g/2-d*δ^2-m*d*δ) - (1+m)*t^2/2 - t^3 ≤
      pwr S.card * (if (S ∩ W).card ≤ 1 then
        (1-Real.exp (-t))*allOn p (S \ W) else 0) := by
  intro p m d g
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hdn : 0 ≤ d := Nat.cast_nonneg _
  by_cases h : (S ∩ W).card ≤ 1
  · rw [if_pos h]
    have hm' : m ≤ 1 := by dsimp only [m]; exact_mod_cast h
    have hcase : m = 0 ∨ m = 1 := by
      rcases (show (S ∩ W).card = 0 ∨ (S ∩ W).card = 1 by omega) with h' | h' <;>
        simp [m,h']
    have he : 2*m*(m-1) = 0 := by rcases hcase with hh | hh <;> rw [hh] <;> norm_num
    have hp : pwr S.card = (1+m)*pwr (S \ W).card := by
      unfold pwr
      conv_lhs => rw [← Finset.card_sdiff_add_card_inter S W, pow_add]
      rcases (show (S ∩ W).card = 0 ∨ (S ∩ W).card = 1 by omega) with h' | h' <;>
        simp [m,h']; ring
    have hg : -d*δ ≤ g := by
      have hs := Finset.sum_le_sum (s := S) (f := fun _ => -δ)
        (g := x) (fun i _ => (hx i).1)
      rw [Finset.sum_const,nsmul_eq_mul] at hs
      dsimp only [d,g]
      linarith only [hs]
    have hl := L80_m91 x δ hx hd (S \ W)
    have hs : -(∑ i ∈ S \ W, x i) ≤ -g := by
      rw [← Finset.sum_neg_distrib]
      dsimp only [g]
      rw [← Finset.sum_neg_distrib (s := S)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun i _ _ => neg_nonneg.mpr (hx i).2
    have hd' : ((S \ W).card:ℝ)*δ^2 ≤ d*δ^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
        (sq_nonneg _)
    rw [hp,he,sub_zero]
    refine (L80_m93 t m (pwr (S \ W).card * allOn p (S \ W)) g d δ ht ht' hm hm'
      hl.2.1 (hl.2.2.trans ?_) hg hdn hδ).trans (le_of_eq (by ring))
    linarith only [hs,hd']
  · rw [if_neg h,mul_zero]
    have hm' : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ (S ∩ W).card by omega)
    have hg : g ≤ 0 := Finset.sum_nonpos fun i _ => (hx i).2
    have h₁ : 1+m-2*m*(m-1) ≤ 0 := by nlinarith
    have h₂ : 1+m-2*m*(m-1)+g/2-d*δ^2-m*d*δ ≤ 0 := by
      linarith only [hg,h₁,mul_nonneg hdn (sq_nonneg δ),mul_nonneg (mul_nonneg hm hdn) hδ]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht h₂,
      mul_nonneg (by linarith only [hm] : 0 ≤ 1+m) (sq_nonneg t),pow_nonneg ht 3]
theorem L80_m95 (U : Block n) {e : Block n} (he : e.card = 2) :
    e ∈ pairs U ↔ e ⊆ U := by
  simp only [pairs,Finset.mem_powersetCard,he,and_true]
theorem L80_m96 (R U : Block n) {c : ℕ} (hu : U ⊆ R) (hc : U.card ≤ c) :
    ((R.powersetCard c).filter fun V => U ⊆ V).card =
      (R.card-U.card).choose (c-U.card) := by
  rw [← Finset.card_sdiff_of_subset hu,← Finset.card_powersetCard]
  refine Finset.card_bij (fun V _ => V \ U) ?_ ?_ ?_
  · intro V hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    obtain ⟨hs,hv⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _),
      by rw [Finset.card_sdiff_of_subset h',hv]⟩
  · intro V hV T hT h
    simpa only [Finset.sdiff_union_of_subset (Finset.mem_filter.mp hV).2,
      Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT).2] using
      congrArg (fun S : Block n => S ∪ U) h
  · intro T hT
    obtain ⟨ht,ht'⟩ := Finset.mem_powersetCard.mp hT
    have hd : Disjoint T U := Finset.disjoint_of_subset_left ht Finset.sdiff_disjoint
    refine ⟨T ∪ U,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (ht.trans Finset.sdiff_subset) hu,?_⟩,Finset.subset_union_right⟩,?_⟩
    · rw [Finset.card_union_of_disjoint hd,ht',Nat.sub_add_cancel hc]
    · ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,Finset.disjoint_left.mp hd h⟩⟩
theorem L80_m97 (R : Block n) (c : ℕ) (hc : 2 ≤ c) (e : Block n)
    (he : e ∈ pairs R) (a : ℝ) :
    (∑ U ∈ R.powersetCard c with e ∈ pairs U, a) =
      (((R.card-2).choose (c-2)):ℝ)*a := by
  obtain ⟨hs,h⟩ := Finset.mem_powersetCard.mp he
  simp_rw [L80_m95 _ h]
  rw [Finset.sum_const,nsmul_eq_mul,L80_m96 R e hs (h.le.trans hc),h]
theorem L80_m98 (R : Block n) (c : ℕ) (hc : 2 ≤ c) (hd : 0 < d R.card)
    (q : ℝ) (e : Block n) :
    (∑ U ∈ R.powersetCard c with e ∈ pairs U, q*(2:ℝ)^(-d c)) =
      if e ∈ pairs R then q*nu R.card c*d c/d R.card else 0 := by
  by_cases he : e ∈ pairs R
  · rw [if_pos he, L80_m97 R c hc e he]
    apply (eq_div_iff hd.ne').mpr
    have h₁ : (R.card.choose c:ℝ)*(c.choose 2:ℝ) =
        (R.card.choose 2:ℝ)*((R.card-2).choose (c-2):ℝ) := by
      exact_mod_cast Nat.choose_mul (n := R.card) hc
    unfold nu d
    linarith only [congrArg (fun z : ℝ => z*(q*(2:ℝ)^(-(c.choose 2:ℝ)))) h₁]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro U hU
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp hU
    exact (he (Finset.powersetCard_mono (Finset.mem_powersetCard.mp hs).1 h)).elim
theorem L80_m99 (R : Block n) (c : ℕ) (hc : 2 ≤ c) (hd : 0 < d R.card)
    (q : ℝ) (g : Block n → ℝ) :
    (∑ U ∈ R.powersetCard c, q*(2:ℝ)^(-d c)*(∑ e ∈ pairs U, g e)) =
      q*nu R.card c*d c/d R.card*(∑ e ∈ pairs R, g e) := by
  have h (U : Block n) (hu : U ∈ R.powersetCard c) :
      q*(2:ℝ)^(-d c)*(∑ e ∈ pairs U, g e) =
        ∑ e ∈ pairs R, (if e ∈ pairs U then q*(2:ℝ)^(-d c) else 0)*g e := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr
      (show pairs U ⊆ pairs R from Finset.powersetCard_mono (Finset.mem_powersetCard.mp hu).1),
      Finset.mul_sum]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [← Finset.sum_mul, ← Finset.sum_filter, L80_m98 R c hc hd q e, if_pos he]
theorem L80_m100 (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (c : ℕ) (hc : 2 ≤ c) (hd : 0 < d M) (q : ℝ) :
    let u := fun S : Block n => fun e : Block n =>
      ∑ U ∈ S.powersetCard c with e ∈ pairs U, q*(2:ℝ)^(-d c)
    let t := q*nu M c*d c/d M
    (∑ e ∈ pairs (Finset.univ : Block n), (u R e + u T e)^2/2) =
      t^2*(d M+d (R ∩ T).card) := by
  intro u t
  have he (S : Block n) (hs : S.card = M) (e : Block n) :
      u S e = if e ∈ pairs S then t else 0 := by
    dsimp only [u,t]
    rw [L80_m98 S c hc (by rw [hs]; exact hd),hs]
  have h₀ (S : Block n) : pairs (Finset.univ : Block n) ∩ pairs S = pairs S :=
    Finset.inter_eq_right.mpr (Finset.powersetCard_mono (Finset.subset_univ S))
  have ha := L80_m27 (pairs (Finset.univ : Block n)) (pairs R) (pairs T) t
  rw [h₀ R,h₀ T, ← L80_m29,h₀ (R ∩ T)] at ha
  have hcard (S : Block n) : ((pairs S).card : ℝ) = d S.card := by
    rw [pairs,Finset.card_powersetCard,d]
  rw [hcard,hcard,hcard,hr,ht, ← Finset.sum_div] at ha
  simp only [he R hr,he T ht]
  rw [← Finset.sum_div]
  linarith only [ha]
theorem L80_m101 (X Y : Fam n) (i : Block n) {q : ℝ} (h : 0 ≤ q) :
    let z := q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    0 ≤ z ∧ z ≤ 2*q := by
  intro z
  unfold z
  split <;> split <;> constructor <;> linarith only [h]
theorem L80_m102 (X Y : Fam n) (q : ℝ) (k : Block n → ℝ) :
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    (∑ i ∈ X ∪ Y, (t i*k i - (t i)^2/2)) =
      q*((∑ i ∈ X, k i)+(∑ i ∈ Y, k i)) -
        q^2/2*((X.card : ℝ)+Y.card+2*((X ∩ Y).card:ℝ)) := by
  intro t
  have ht (i) : t i = (if i ∈ X then q else 0) + (if i ∈ Y then q else 0) := by
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [t,hx,hy]; ring
  have hX : (X ∪ Y) ∩ X = X := Finset.inter_eq_right.mpr Finset.subset_union_left
  have hY : (X ∪ Y) ∩ Y = Y := Finset.inter_eq_right.mpr Finset.subset_union_right
  have hI : (X ∪ Y) ∩ (X ∩ Y) = X ∩ Y :=
    Finset.inter_eq_right.mpr fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_inter.mp h).1)
  have h₁ := L80_m26 (X ∪ Y) X Y q k
  have h₂ := L80_m27 (X ∪ Y) X Y q
  simp only [← ht,hX,hY,hI,← Finset.sum_div] at h₁ h₂
  rw [Finset.sum_sub_distrib,h₁,← Finset.sum_div]
  linarith only [h₂]
theorem L80_m103 (c : ℕ) (H : Fam n) (R T : Block n) (hr : R.card = M) (ht : T.card = M) :
    let X := clean c H R
    let Y := clean c H T
    ((X.card : ℝ)+Y.card+2*((X ∩ Y).card:ℝ)) ≤
      2*((M.choose c:ℝ)+((R ∩ T).card.choose c:ℝ)) := by
  intro X Y
  have hc (S : Block n) : (clean c H S).card ≤ S.card.choose c := by
    rw [← Finset.card_powersetCard]
    exact Finset.card_filter_le _ _
  have hi : X ∩ Y ⊆ (R ∩ T).powersetCard c := by
    intro U hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
    obtain ⟨h₃,h₄⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1
    have h₅ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₂).1).1
    exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_inter.mpr ⟨h₃ h,h₅ h⟩,h₄⟩
  have hR := hc R
  have hT := hc T
  have hI := Finset.card_le_card hi
  rw [Finset.card_powersetCard] at hI
  rw [hr] at hR
  rw [ht] at hT
  linarith only [(Nat.cast_le (α := ℝ)).mpr hR, (Nat.cast_le (α := ℝ)).mpr hT,
    (Nat.cast_le (α := ℝ)).mpr hI]
theorem L80_m104 (c : ℕ) :
    (2:ℝ)^(-d c) * pwr (c.choose 2) = 1 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),d,Real.rpow_natCast,pwr,
    inv_mul_cancel₀ (by positivity)]
theorem L80_m105 (c : ℕ) (H W : Fam n) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (x : Block n → ℝ) (δ q : ℝ) (hx : ∀ i, -δ ≤ x i ∧ x i ≤ 0)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hq : 0 ≤ q) (hq' : 2*q ≤ 1) :
    let X := clean c H R
    let Y := clean c H T
    let p := fun i => Real.exp (x i)/(1+Real.exp (x i))
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let m := fun U => ((pairs U ∩ W).card : ℝ)
    let k := fun U => 1 + m U - 2*m U*(m U-1) + (∑ i ∈ pairs U, x i)/2 -
      d c*δ^2 - m U*d c*δ - m U*q - 4*q^2
    let a := (2:ℝ)^(-d c)
    q*a*((∑ U ∈ X, k U)+(∑ U ∈ Y, k U)) - q^2*(nu M c + nu (R ∩ T).card c) ≤
      ∑ U ∈ X ∪ Y, if (pairs U ∩ W).card ≤ 1 then
        (1-Real.exp (-t U))*allOn p (pairs U \ W) else 0 := by
  intro X Y p t m k a
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have h₁ := L80_m102 X Y q k
  have h₂ := L80_m103 c H R T hr ht
  have hm (U : Block n) (hU : U ∈ X ∪ Y) : U.card = c := by
    rcases Finset.mem_union.mp hU with h | h <;>
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
  calc
    _ ≤ a * (∑ U ∈ X ∪ Y, (t U*k U - (t U)^2/2)) := by
      change (∑ i ∈ X ∪ Y, (t i*k i - (t i)^2/2)) = _ at h₁
      rw [h₁]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha (sq_nonneg q))
      dsimp only [a,nu,X,Y] at h₃ ⊢
      linarith only [h₃]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U hU
      have ht₁ : 0 ≤ t U ∧ t U ≤ 2*q := L80_m101 X Y U hq
      have hl := L80_m94 x δ hx hδ hd (t U) ht₁.1 (ht₁.2.trans hq') (pairs U) W
      have hp : (pairs U).card = c.choose 2 := by rw [pairs,Finset.card_powersetCard,hm U hU]
      have ht₂ := mul_le_mul_of_nonneg_left ht₁.2
        (mul_nonneg (show 0 ≤ m U from Nat.cast_nonneg _) ht₁.1)
      have ht₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁.1 ht₁.2 2) ht₁.1
      dsimp only at hl
      rw [hp] at hl
      have hbound : t U*k U - (t U)^2/2 ≤
          pwr (c.choose 2)*(if (pairs U ∩ W).card ≤ 1 then
            (1-Real.exp (-t U))*allOn p (pairs U \ W) else 0) := by
        refine le_trans ?_ hl
        dsimp only [k,m,d] at ht₂ ⊢
        linarith only [ht₂,ht₃]
      have h₃ := mul_le_mul_of_nonneg_left hbound ha
      rw [← mul_assoc, show a * pwr (c.choose 2) = 1 from L80_m104 c,one_mul] at h₃
      exact h₃
theorem L80_m106 {α : Type} [DecidableEq α] (X S : Finset α) (hs : X ⊆ S)
    (m g j : α → ℝ) (a b : ℝ) (hm : ∀ i, 0 ≤ m i) (hj : ∀ i, 0 ≤ j i)
    (hg : ∀ i, g i ≤ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (X.card : ℝ) + (∑ i ∈ S, (m i+g i/2)) -
      ((S.card:ℝ)*a + b*(∑ i ∈ S, m i) + 2*(∑ i ∈ S, j i) + (∑ i ∈ S \ X, m i)) ≤
    ∑ i ∈ X, (1+m i-2*j i+g i/2-a-m i*b) := by
  have h (i : α) : 0 ≤ a + b*m i + 2*j i :=
    add_nonneg (add_nonneg ha (mul_nonneg hb (hm i))) (mul_nonneg (by norm_num) (hj i))
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => a+b*m i+2*j i)
    hs (fun i _ _ => h i)
  have h₂ := Finset.sum_nonpos (s := S \ X) (f := fun i => g i/2)
    (fun i _ => div_nonpos_of_nonpos_of_nonneg (hg i) (by norm_num))
  have h₃ := Finset.sum_sdiff (f := m) hs
  have h₄ := Finset.sum_sdiff (f := fun i => g i/2) hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄]
theorem L80_m107 (R : Block n) (c : ℕ) (hc : 2 ≤ c) (hd : 0 < d R.card)
    (W : Fam n) (q : ℝ) (x : Block n → ℝ) :
    let t := q*nu R.card c*d c/d R.card
    q*(2:ℝ)^(-d c)*(∑ U ∈ R.powersetCard c,
       (((pairs U ∩ W).card:ℝ)+(∑ e ∈ pairs U, x e)/2)) =
      t*(((W ∩ pairs R).card:ℝ)+(∑ e ∈ pairs R, x e)/2) := by
  intro t
  have hh (S : Fam n) : ((S ∩ W).card:ℝ) = ∑ e ∈ S, if e ∈ W then (1:ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := L80_m99 R c hc hd q (fun e => (if e ∈ W then 1 else 0)+x e/2)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← hh, ← Finset.mul_sum] at h
  rw [Finset.inter_comm W]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  exact h
theorem L80_m108 (R T : Block n) (h : ℝ) :
    let x := fun e => (if e ∈ pairs R then h else 0) + (if e ∈ pairs T then h else 0)
    (∑ e ∈ pairs R, x e) + (∑ e ∈ pairs T, x e) =
      h*(d R.card + d T.card + 2*d (R ∩ T).card) := by
  intro x
  have he (S : Block n) : ((pairs S).card : ℝ) = d S.card := by
    rw [pairs,Finset.card_powersetCard,d]
  have hu (S : Fam n) : (∑ e ∈ S, x e) =
      h*(((S ∩ pairs R).card:ℝ)+(S ∩ pairs T).card) := by
    simpa only [x,mul_one,Finset.sum_const,nsmul_eq_mul] using
      L80_m26 S (pairs R) (pairs T) h (fun _ => 1)
  rw [hu,hu,Finset.inter_comm (pairs T) (pairs R),← L80_m29 R T]
  simp only [Finset.inter_self,he]
  ring
theorem L80_m109 (c : ℕ) (H W : Fam n) (R : Block n)
    (x : Block n → ℝ) (hx : ∀ e, x e ≤ 0) (δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 ≤ q) :
    let X := clean c H R
    let S := R.powersetCard c
    let m := fun U => ((pairs U ∩ W).card : ℝ)
    let k := fun U => 1 + m U - 2*m U*(m U-1) + (∑ i ∈ pairs U, x i)/2 -
      d c*δ^2 - m U*d c*δ - m U*q - 4*q^2
    let loss := (S.card:ℝ)*(d c*δ^2+4*q^2) + (d c*δ+q)*(∑ i ∈ S, m i) +
      2*(∑ i ∈ S, m i*(m i-1)) + (∑ i ∈ S \ X, m i)
    (X.card:ℝ) + (∑ U ∈ S, (m U + (∑ i ∈ pairs U, x i)/2)) - loss ≤
      ∑ U ∈ X, k U := by
  intro X S m k loss
  have hm (i) : 0 ≤ m i := Nat.cast_nonneg _
  have hj (i) : 0 ≤ m i*(m i-1) := by
    by_cases h : (pairs i ∩ W).card = 0
    · simp [m,h]
    · have h' : 1 ≤ m i := by
        dsimp only [m]
        exact_mod_cast (show 1 ≤ (pairs i ∩ W).card by omega)
      exact mul_nonneg (hm i) (sub_nonneg.mpr h')
  have hdc : 0 ≤ d c := Nat.cast_nonneg _
  refine (L80_m106 X S (Finset.filter_subset _ _) m (fun i => ∑ e ∈ pairs i, x e)
    (fun i => m i*(m i-1)) (d c*δ^2+4*q^2) (d c*δ+q) hm hj
    (fun i => Finset.sum_nonpos fun e _ => hx e) (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp only [k]
  ring
theorem L80_m110 (c : ℕ) (H W : Fam n) (R : Block n) (hc : 2 ≤ c)
    (hd : 0 < d R.card) (x : Block n → ℝ) (hx : ∀ e, x e ≤ 0)
    (δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 ≤ q) :
    let X := clean c H R
    let S := R.powersetCard c
    let m := fun U => ((pairs U ∩ W).card : ℝ)
    let k := fun U => 1 + m U - 2*m U*(m U-1) + (∑ i ∈ pairs U, x i)/2 -
      d c*δ^2 - m U*d c*δ - m U*q - 4*q^2
    let a := (2:ℝ)^(-d c)
    let loss := q*a*((S.card:ℝ)*(d c*δ^2+4*q^2) + (d c*δ+q)*(∑ i ∈ S, m i) +
      2*(∑ i ∈ S, m i*(m i-1)) + (∑ i ∈ S \ X, m i))
    q*(X.card/pwr (c.choose 2)) + q*nu R.card c*d c/d R.card *
      (((W ∩ pairs R).card:ℝ)+(∑ e ∈ pairs R, x e)/2) - loss ≤
      q*a*(∑ U ∈ X, k U) := by
  intro X S m k a loss
  have h₁ := mul_le_mul_of_nonneg_left (L80_m109 c H W R x hx δ q hδ hq)
    (show 0 ≤ q*a by dsimp only [a]; positivity)
  have h₂ := L80_m107 R c hc hd W q x
  have he : (X.card:ℝ)/pwr (c.choose 2) = X.card*a := by
    rw [div_eq_mul_inv]
    dsimp only [a]
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),d,Real.rpow_natCast,pwr]
  rw [he]
  dsimp only [loss,a,k,m,X,S] at *
  linarith only [h₁,h₂]
theorem L80_m111 (X Y : Fam n) (i : Block n) {h δ : ℝ} (hl : -δ ≤ 2*h) (hh : h ≤ 0) :
    let z := (if i ∈ X then h else 0) + (if i ∈ Y then h else 0);
    -δ ≤ z ∧ z ≤ 0 := by
  intro z
  unfold z
  split <;> split <;> constructor <;> linarith only [hl,hh]
theorem L80_m112 (c : ℕ) (H W : Fam n) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (hc : 2 ≤ c) (hM : 0 < d M) (h δ q : ℝ) (hlo : -δ ≤ 2*h) (hhi : h ≤ 0)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hq : 0 ≤ q) (hq' : 2*q ≤ 1) :
    let X := clean c H R
    let Y := clean c H T
    let x := fun e => (if e ∈ free H R then h else 0) + (if e ∈ free H T then h else 0)
    let p := fun i => Real.exp (x i)/(1+Real.exp (x i))
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let m := fun U => ((pairs U ∩ W).card : ℝ)
    let a := (2:ℝ)^(-d c)
    let A := fun S => (clean c H S).card/pwr (c.choose 2)
    let t₀ := q*nu M c*d c/d M
    let loss := fun B : Block n =>
      let S := B.powersetCard c
      q*a*((S.card:ℝ)*(d c*δ^2+4*q^2) + (d c*δ+q)*(∑ i ∈ S, m i) +
        2*(∑ i ∈ S, m i*(m i-1)) + (∑ i ∈ S \ clean c H B, m i))
    q*(A R+A T) - q^2*(nu M c+nu (R ∩ T).card c) +
      t₀*(((W ∩ pairs R).card:ℝ)+(W ∩ pairs T).card + h*(d M + d (R ∩ T).card)) -
      (loss R+loss T) ≤
    ∑ U ∈ X ∪ Y, if (pairs U ∩ W).card ≤ 1 then
      (1-Real.exp (-t U))*allOn p (pairs U \ W) else 0 := by
  intro X Y x p t m a A t₀ loss
  have hx (e) : -δ ≤ x e ∧ x e ≤ 0 := L80_m111 (free H R) (free H T) e hlo hhi
  let g := fun e => (if e ∈ pairs R then h else 0) + (if e ∈ pairs T then h else 0)
  have hg (e) : g e ≤ x e := by
    have h₀ (S : Block n) : (if e ∈ pairs S then h else 0) ≤
        (if e ∈ free H S then h else 0) := by
      by_cases h₁ : e ∈ free H S
      · rw [if_pos h₁,if_pos (Finset.mem_sdiff.mp h₁).1]
      · rw [if_neg h₁]
        split <;> linarith only [hhi]
    exact add_le_add (h₀ R) (h₀ T)
  have h₁ := L80_m110 c H W R hc (by rw [hr]; exact hM) x (fun i => (hx i).2) δ q hδ hq
  have h₂ := L80_m110 c H W T hc (by rw [ht]; exact hM) x (fun i => (hx i).2) δ q hδ hq
  have h₃ := L80_m108 R T h
  have h₄ : 0 ≤ t₀ := by
    dsimp only [t₀]
    unfold nu d
    positivity
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add
    (Finset.sum_le_sum (s := pairs R) (fun i _ => hg i))
    (Finset.sum_le_sum (s := pairs T) (fun i _ => hg i))) h₄
  have h₆ := mul_le_mul_of_nonneg_left h₃.le h₄
  have h₇ := mul_le_mul_of_nonneg_left h₃.ge h₄
  refine le_trans ?_ (L80_m105 c H W R T hr ht x δ q hx hδ hd hq hq')
  dsimp only [X,Y,a,A,loss,m,t₀,g] at h₁ h₂ h₅ h₆ h₇ ⊢
  rw [hr] at h₁
  rw [ht] at h₂
  rw [hr,ht] at h₇
  linarith only [h₁,h₂,h₅,h₇]
theorem L80_m113 (U R : Block n) (c : ℕ) :
    ((R.powersetCard c).filter fun V => U ⊆ V).card ≤
      (R.card-U.card).choose (c-U.card) := by
  rcases ((R.powersetCard c).filter fun V => U ⊆ V).eq_empty_or_nonempty with h | ⟨V,hV⟩
  · rw [h,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp hV
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
  exact (L80_m96 R U (h'.trans hs) ((Finset.card_le_card h').trans hc.le)).le
theorem L80_m114 (e f : Block n) (he : e.card = 2) (hf : f.card = 2)
    (hne : f ≠ e) : (e ∪ f).card = if Disjoint e f then 4 else 3 := by
  by_cases hd : Disjoint e f
  · rw [if_pos hd, Finset.card_union_of_disjoint hd, he,hf]
  · rw [if_neg hd]
    have hh := Finset.card_union_add_card_inter e f
    have h₁ : (e ∩ f).card ≠ 0 :=
      fun h => hd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h))
    have h₂ : (e ∩ f).card < 2 := by
      by_contra! h
      have hl := Finset.eq_of_subset_of_card_le (show e ∩ f ⊆ e from Finset.inter_subset_left)
        (by omega)
      have hr := Finset.eq_of_subset_of_card_le (show e ∩ f ⊆ f from Finset.inter_subset_right)
        (by omega)
      exact hne (hr.symm.trans hl)
    omega
theorem L80_m115 (R : Block n) (c : ℕ) (e f : Block n)
    (he : e.card = 2) (hf : f.card = 2) (hne : f ≠ e) :
    (∑ U ∈ R.powersetCard c, if e ∈ pairs U ∧ f ∈ pairs U then (1:ℝ) else 0) ≤
      if Disjoint e f then (((R.card-4).choose (c-4)):ℝ)
      else (((R.card-3).choose (c-3)):ℝ) := by
  rw [Finset.sum_boole]
  have h : ((R.powersetCard c).filter fun U => e ∈ pairs U ∧ f ∈ pairs U) =
      ((R.powersetCard c).filter fun U => (e ∪ f) ⊆ U) := by
    ext U
    simp only [Finset.mem_filter,L80_m95 U he,L80_m95 U hf,Finset.union_subset_iff]
  have ht := (Nat.cast_le (α := ℝ)).mpr (L80_m113 (e ∪ f) R c)
  rw [L80_m114 e f he hf hne] at ht
  rw [h]
  by_cases hD : Disjoint e f <;> simpa only [hD,if_true,if_false] using ht
theorem L80_m116 (S : Fam n) (v : Fin n) :
    num S (fun e => v ∈ e) = ∑ e ∈ S, if v ∈ e then (1:ℝ) else 0 := by
  rw [Finset.sum_boole,num]
  congr 2
  ext e
  simp only [Finset.mem_filter]
theorem L80_m117 (B : Fam n) (e : Block n) (he : e.card = 2) (Δ : ℝ)
    (hB : ∀ v : Fin n, num B (fun f => v ∈ f) ≤ Δ) :
    (((B.erase e).filter (fun f => ¬Disjoint e f)).card : ℝ) ≤ 2*Δ := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp he
  let S := fun v : Fin n => B.filter (fun f => v ∈ f)
  have h (v) : ((S v).card:ℝ) ≤ Δ := by
    simpa only [L80_m116,Finset.sum_boole,S] using hB v
  have hs : (B.erase {x,y}).filter (fun f => ¬Disjoint ({x,y} : Block n) f) ⊆ S x ∪ S y := by
    intro f hf
    obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hf
    have hmem := (Finset.mem_erase.mp hb).2
    obtain ⟨i,hi,hf'⟩ := Finset.not_disjoint_iff.mp hd
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hmem,hf'⟩))
    · obtain rfl := Finset.mem_singleton.mp hi
      exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hmem,hf'⟩))
  have ht := (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at ht
  linarith only [ht,h x,h y]
theorem L80_m118 (R : Block n) (c : ℕ) (B : Fam n)
    (hp : ∀ f ∈ B, f.card = 2) (e : Block n) (he : e.card = 2)
    (Δ : ℝ) (hB : ∀ v : Fin n, num B (fun f => v ∈ f) ≤ Δ) :
    (∑ U ∈ R.powersetCard c, if e ∈ pairs U then ((pairs U ∩ B.erase e).card:ℝ) else 0) ≤
      (B.card:ℝ)*((R.card-4).choose (c-4):ℝ) + 2*Δ*((R.card-3).choose (c-3):ℝ) := by
  let a := ((R.card-4).choose (c-4):ℝ)
  let b := ((R.card-3).choose (c-3):ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have h₀ (U : Block n) : (if e ∈ pairs U then ((pairs U ∩ B.erase e).card:ℝ) else 0) =
      ∑ f ∈ B.erase e, if e ∈ pairs U ∧ f ∈ pairs U then (1:ℝ) else 0 := by
    by_cases h : e ∈ pairs U
    · simp only [h,true_and,if_true]
      rw [Finset.sum_ite_mem,Finset.inter_comm,Finset.sum_const,nsmul_eq_mul,mul_one]
    · simp [h]
  simp_rw [h₀]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ f ∈ B.erase e,
    (a + (if ¬Disjoint e f then (1:ℝ) else 0)*b)) ?_ ?_
  · refine Finset.sum_le_sum ?_
    intro f hf
    obtain ⟨hne,hf'⟩ := Finset.mem_erase.mp hf
    refine (L80_m115 R c e f he (hp f hf') hne).trans ?_
    change (if Disjoint e f then a else b) ≤ _
    by_cases h : Disjoint e f <;> simp [h,ha]
  · rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_boole,
      Finset.sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) ha)
      (mul_le_mul_of_nonneg_right (L80_m117 B e he Δ hB) hb)
theorem L80_m119 (R : Block n) (c : ℕ) (W : Fam n)
    (hp : ∀ e ∈ W, e.card = 2) :
    (∑ U ∈ R.powersetCard c, ((pairs U ∩ W).card:ℝ)) ≤
    (W.card:ℝ)*((R.card-2).choose (c-2):ℝ) := by
  have h₀ (U : Block n) : ((pairs U ∩ W).card:ℝ) =
      ∑ e ∈ W, if e ∈ pairs U then (1:ℝ) else 0 := by
    rw [Finset.sum_ite_mem,Finset.inter_comm,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [h₀]
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro e he
  simp_rw [L80_m95 _ (hp e he)]
  rw [Finset.sum_boole]
  have h := L80_m113 e R c
  rw [hp e he] at h
  exact Nat.cast_le.mpr h
theorem L80_m120 (U : Block n) (W F : Fam n) (hd : Disjoint W F) :
    let m := ((pairs U ∩ W).card:ℝ)
    let j := ((pairs U ∩ F).card:ℝ)
    m*(m-1+j) =
      ∑ e ∈ W, if e ∈ pairs U then ((pairs U ∩ (W ∪ F).erase e).card : ℝ) else 0 := by
  intro m j
  rw [Finset.sum_ite_mem,Finset.inter_comm]
  change ((pairs U ∩ W).card:ℝ)*(m-1+j) = _
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro e he
  have h₁ : Disjoint (pairs U ∩ W) (pairs U ∩ F) :=
    Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp h').2
  have h₂ : pairs U ∩ (W ∪ F).erase e = ((pairs U ∩ W) ∪ (pairs U ∩ F)).erase e := by
    ext f
    simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_union]
    tauto
  have h₃ : e ∈ (pairs U ∩ W) ∪ (pairs U ∩ F) := Finset.mem_union.mpr (.inl he)
  have h₄ := Finset.card_pos.mpr ⟨e,h₃⟩
  rw [h₂,Finset.card_erase_of_mem h₃,Nat.cast_sub h₄,Finset.card_union_of_disjoint h₁,
      Nat.cast_add,Nat.cast_one]
  dsimp only [m,j]
  ring
theorem L80_m121 (R : Block n) (c : ℕ) (W H : Fam n) (hd : Disjoint W (inside H))
    (hp : ∀ f ∈ W ∪ inside H, f.card = 2)
    (Δ : ℝ) (hB : ∀ v : Fin n, num (W ∪ inside H) (fun f => v ∈ f) ≤ Δ) :
    let m := fun U => ((pairs U ∩ W).card:ℝ)
    let S := R.powersetCard c
    2*(∑ U ∈ S, m U*(m U-1)) + (∑ U ∈ S \ clean c H R, m U) ≤
      2*W.card*(((W ∪ inside H).card:ℝ)*((R.card-4).choose (c-4):ℝ) +
        2*Δ*((R.card-3).choose (c-3):ℝ)) := by
  intro m S
  let j := fun U => ((pairs U ∩ inside H).card:ℝ)
  have hij (U) : 0 ≤ 2*m U*j U := by dsimp only [m,j]; positivity
  have h₁ : (∑ U ∈ S \ clean c H R, m U) ≤ ∑ U ∈ S, 2*m U*j U := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show S \ clean c H R ⊆ S from Finset.sdiff_subset) (fun i _ _ => hij i))
    refine Finset.sum_le_sum ?_
    intro U hU
    obtain ⟨hu,hc⟩ := Finset.mem_sdiff.mp hU
    have hj : (pairs U ∩ inside H).card ≠ 0 := fun h =>
      hc (Finset.mem_filter.mpr ⟨hu,Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp h)⟩)
    have hj' : 1 ≤ j U := by
      dsimp only [j]
      exact_mod_cast (show 1 ≤ (pairs U ∩ inside H).card by omega)
    have hm : 0 ≤ m U := Nat.cast_nonneg _
    linarith only [hm,mul_le_mul_of_nonneg_left hj' hm]
  refine le_trans (add_le_add le_rfl h₁) ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  have hi (U) : 2*(m U*(m U-1)) + 2*m U*j U =
      2*(∑ e ∈ W, if e ∈ pairs U then ((pairs U ∩ (W ∪ inside H).erase e).card:ℝ) else 0) := by
    rw [← L80_m120 U W (inside H) hd]
    dsimp only [j,m]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun e he =>
    L80_m118 R c _ hp e (hp e (Finset.mem_union.mpr (.inl he))) Δ hB
theorem L80_m122 (hn : cutoff ≤ n) (h : Dense n b y) :
    4 ≤ b-1 ∧ d (b-1) ≤ powN n (1/1000) := by
  obtain ⟨hc,hb,hp⟩ := L80_m46 hn h
  obtain ⟨hn',hl,hz⟩ := L80_m41 hn
  refine ⟨(L80_m45 hn h).1,?_⟩
  · have h₀ : ((b-1:ℕ):ℝ) ≤ 2*L n :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hb
    rw [d,Nat.cast_choose_two]
    have hc' : 0 ≤ ((b-1:ℕ):ℝ) := Nat.cast_nonneg _
    have hll : 0 ≤ L n := by linarith only [hl]
    linarith only [hz,mul_le_mul h₀ h₀ hc' (by positivity),hc',sq_nonneg (L n)]
theorem L80_m123 (hn : cutoff ≤ n) (h : Dense n b y) :
    2*((b:ℝ)+1) ≤ powN n (1/1000) ∧ (b:ℝ) ≤ (n:ℝ)/4 := by
  obtain ⟨hn',hl,hz⟩ := L80_m41 hn
  have hb := (L80_m46 hn h).2.1
  have ha := L80_m49 hn (show (1:ℝ)/1000 ≤ 1 by norm_num)
  rw [show powN n 1 = n from Real.rpow_one _] at ha
  constructor <;> linarith only [ha,hz,hb,hl,sq_nonneg (L n - 1)]
theorem L80_m124 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M)
    {t : ℕ} (ht : t ≤ b) {l : ℕ} (hl : l ≤ t) :
    ((M-l).choose (t-l):ℝ) ≤ (M.choose t:ℝ) * powN n (-999/1000*l) := by
  obtain ⟨h₀,h₁⟩ := L80_m123 hn h
  have hn' := (L80_m41 hn).1
  induction l with
  | zero => simp [powN]
  | succ j ih =>
    have h₂ : 85*(n:ℝ) ≤ 100*(M:ℝ) := by exact_mod_cast hM
    have h₃ : (M:ℝ) ≤ ((M-j:ℕ):ℝ)+b := by exact_mod_cast (show M ≤ M-j+b by omega)
    have hm : (n:ℝ)/2 ≤ ((M-j:ℕ):ℝ) := by linarith only [h₁,h₂,h₃]
    have hh : ((t-j:ℕ):ℝ) ≤ (b:ℝ) := Nat.cast_le.mpr (by omega)
    have he : powN n (-999/1000)*(n:ℝ) = powN n (1/1000) := by
      calc
        _ = powN n (-999/1000)*powN n 1 := by rw [powN,powN,Real.rpow_one]
        _ = _ := by rw [L80_m43 hn']; norm_num
    have hz : 0 ≤ powN n (-999/1000) := by unfold powN; positivity
    have hj : ((t-j:ℕ):ℝ) ≤ powN n (-999/1000)*((M-j:ℕ):ℝ) := by
      linarith only [he,hh,h₀,mul_le_mul_of_nonneg_left hm hz]
    have hid := Nat.choose_mul (n := M-j) (k := t-j) (s := 1) (by omega)
    rw [Nat.choose_one_right,Nat.choose_one_right,Nat.sub_sub M j 1,Nat.sub_sub t j 1] at hid
    have hi : (((M-j).choose (t-j)):ℝ)*((t-j:ℕ):ℝ) =
        ((M-j:ℕ):ℝ)*(((M-(j+1)).choose (t-(j+1))):ℝ) := by exact_mod_cast hid
    rw [Nat.cast_succ,mul_add,mul_one,← L80_m43 hn',← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) hz)
    apply (mul_le_mul_iff_left₀ (by linarith only [hm,hn'] : 0 < ((M-j:ℕ):ℝ))).mp
    rw [mul_comm _ ((M-j:ℕ):ℝ),← hi,mul_assoc _ (powN _ _)]
    exact mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
theorem L80_m125 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M)
    {t : ℕ} (ht : t ≤ b) (ht' : 4 ≤ t) {a b' z C : ℝ}
    (hC : C ≤ powN n a)
    (ha : a + -999/1000*4 ≤ z) (hb : b' + -999/1000*3 ≤ z) :
    C*((M-4).choose (t-4):ℝ) + 2*powN n b'*((M-3).choose (t-3):ℝ) ≤
      3*((M.choose t:ℝ)*powN n z) := by
  have hn' := (L80_m41 hn).1
  have h₁ := mul_le_mul hC (L80_m124 hn h hM ht ht')
    (Nat.cast_nonneg _) (by unfold powN; positivity)
  have h₂ := mul_le_mul_of_nonneg_left (L80_m124 hn h hM ht (show 3 ≤ t by omega))
    (show 0 ≤ powN n b' by unfold powN; positivity)
  rw [mul_left_comm,L80_m43 hn'] at h₁ h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (L80_m49 hn ha)
    (Nat.cast_nonneg (α := ℝ) (M.choose t)),mul_le_mul_of_nonneg_left (L80_m49 hn hb)
    (Nat.cast_nonneg (α := ℝ) (M.choose t))]
theorem L80_m126 (S : Fam n) (hp : ∀ e ∈ S, e.card = 2) (Δ : ℝ)
    (hs : ∀ v : Fin n, num S (fun e => v ∈ e) ≤ Δ) :
    (S.card:ℝ) ≤ (n:ℝ)*Δ := by
  have h (e : Block n) (he : e ∈ S) :
      (∑ v : Fin n, if v ∈ e then (1:ℝ) else 0) = 2 := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (Finset.subset_univ e),Finset.sum_const,nsmul_eq_mul,hp e he]
    norm_num
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
  simp_rw [L80_m116] at h₁
  rw [Finset.sum_comm,Finset.sum_congr rfl h,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h₁
  linarith only [h₁,Nat.cast_nonneg (α := ℝ) S.card]
theorem L80_m127 {S T U : Fam n} (hs : S ⊆ T ∪ U) (v : Fin n) :
    num S (fun e => v ∈ e) ≤ num T (fun e => v ∈ e) + num U (fun e => v ∈ e) := by
  let g := fun B : Fam n => B.filter (fun e => v ∈ e)
  have he (B : Fam n) : num B (fun e => v ∈ e) = ((g B).card:ℝ) := by
    rw [L80_m116,Finset.sum_boole]
  rw [he,he,he,← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e h
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
  rcases Finset.mem_union.mp (hs h₁) with hx | hx
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hx,h₂⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hx,h₂⟩))
theorem L80_m128 {P : Fam n} {R : Block n} {c : ℕ}
    (hp : P ∈ shapes R K c r) (v : Fin n) :
    num (inside P) (fun e => v ∈ e) ≤ d c := by
  have hd := (L80_m17 hp).1
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  let S := (inside P).filter fun e => v ∈ e
  rw [L80_m116,Finset.sum_boole]
  by_cases hs : S.Nonempty
  · obtain ⟨e,he⟩ := hs
    obtain ⟨he',hv⟩ := Finset.mem_filter.mp he
    obtain ⟨U,hu,hu'⟩ := Finset.mem_biUnion.mp he'
    have hvu := (Finset.mem_powersetCard.mp hu').1 hv
    have hsub : S ⊆ pairs U := by
      intro f hf
      obtain ⟨hf',hv'⟩ := Finset.mem_filter.mp hf
      obtain ⟨V,hv₁,hv₂⟩ := Finset.mem_biUnion.mp hf'
      by_cases h : U = V
      · rw [h]
        exact hv₂
      · exact False.elim (Finset.disjoint_left.mp (hd hu hv₁ h) hvu
          ((Finset.mem_powersetCard.mp hv₂).1 hv'))
    unfold d
    apply Nat.cast_le.mpr
    refine (Finset.card_le_card hsub).trans ?_
    rw [pairs,Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 (hp.1.2.2.2 U hu).2
  · have hem : S = ∅ := by
      ext i
      exact iff_of_false (fun hi => hs ⟨i,hi⟩) (Finset.notMem_empty i)
    change (S.card:ℝ) ≤ d c
    rw [hem, Finset.card_empty,Nat.cast_zero]
    exact Nat.cast_nonneg _
theorem L80_m129 (P : Fam n) : ∀ e ∈ inside P, e.card = 2 := by
  intro e he
  obtain ⟨_,_,hf⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_powersetCard.mp hf).2
theorem L80_m130 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r)
    {R T : Block n} {P Q : Fam n}
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let B := W ∪ inside H
    Disjoint W (inside H) ∧ (∀ e ∈ B, e.card = 2) ∧
      (W.card:ℝ) ≤ powN n (1001/1000) ∧
      (∀ v : Fin n, num B (fun e => v ∈ e) ≤ powN n (520/1000)) ∧
      (B.card:ℝ) ≤ powN n (1520/1000) := by
  intro W B
  have hs : W ⊆ inside P ∪ inside Q := by
    intro e he
    rcases Finset.mem_union.mp he with hf | hf
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mp hf).1)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mp hf).1)
  have hB (e) (he : e ∈ B) : e.card = 2 := by
    rcases Finset.mem_union.mp he with hw | hf
    · rcases Finset.mem_union.mp (hs hw) with h' | h'
      · exact L80_m129 _ _ h'
      · exact L80_m129 _ _ h'
    · exact L80_m129 _ _ hf
  have hΔ (v : Fin n) : num B (fun e => v ∈ e) ≤ powN n (520/1000) := by
    have h₁ := (L80_m127 hs v).trans (add_le_add (L80_m128 hp v) (L80_m128 hq v))
    have h₂ := (L80_m127 (show B ⊆ W ∪ inside H from fun _ h => h) v).trans
      (add_le_add h₁ (u.hg.1.1 v))
    have h₃ := (L80_m122 hn h).2.trans
      (L80_m49 hn (show (1:ℝ)/1000 ≤ 519/1000 by norm_num))
    have h₄ := L80_m49 hn (show max 0 y + 1/10000 ≤ 519/1000 by
      have hh : max 0 y ≤ 51/100 := max_le (by norm_num) h.2.2.2
      linarith only [hh])
    have h₅ := L80_m50 hn (x := 519/1000) (y := 520/1000) (a := 3)
      (by norm_num) (by norm_num)
    linarith only [h₂,h₃,h₄,h₅]
  refine ⟨?_,hB,?_,hΔ,?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro e he hf
    rcases Finset.mem_union.mp he with hw | hw <;> exact (Finset.mem_sdiff.mp hw).2 hf
  · have h₁ := (Nat.cast_le (α := ℝ)).mpr
      ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
    rw [Nat.cast_add,(L80_m17 hp).2.2,(L80_m17 hq).2.2] at h₁
    have h₂ := (L80_m48 hn h u).2.2
    have h₃ := L80_m44 hn (a := 4*(L n)^2) (x := 1) (y := 1001/1000)
      (by linarith only [sq_nonneg (L n)]) (by norm_num)
    rw [show powN n 1 = n from Real.rpow_one _] at h₃
    linarith only [h₁,h₂,h₃]
  · refine (L80_m126 B hB _ hΔ).trans ?_
    have h₁ := L80_m43 (L80_m41 hn).1 1 (520/1000)
    rw [show powN n 1 = n from Real.rpow_one _] at h₁
    rw [h₁]
    exact L80_m49 hn (by norm_num)
theorem L80_m131 (hn : cutoff ≤ n) (h : Dense n b y)
    {R : Block n} (hR : 85*n ≤ 100*R.card)
    (W : Fam n) (hp : ∀ e ∈ W, e.card = 2) (hw : (W.card:ℝ) ≤ powN n (1001/1000)) :
    (∑ U ∈ R.powersetCard (b-1), ((pairs U ∩ W).card:ℝ)) ≤
    ((R.powersetCard (b-1)).card:ℝ) * powN n (-997/1000) := by
  refine (L80_m119 R (b-1) W hp).trans ?_
  rw [Finset.card_powersetCard]
  refine (mul_le_mul hw (L80_m124 hn h hR (Nat.sub_le b 1) (L80_m46 hn h).1)
    (Nat.cast_nonneg _) (by unfold powN; positivity)).trans ?_
  rw [mul_left_comm, L80_m43 (L80_m41 hn).1]
  exact mul_le_mul_of_nonneg_left (L80_m49 hn (by norm_num)) (Nat.cast_nonneg _)
theorem L80_m132 (hn : cutoff ≤ n) (h : Dense n b y)
    {R : Block n} (hR : 85*n ≤ 100*R.card)
    (W : Fam n) (hd : Disjoint W (inside H)) (hp : ∀ e ∈ W ∪ inside H, e.card = 2)
    (hw : (W.card:ℝ) ≤ powN n (1001/1000))
    (hΔ : ∀ v : Fin n, num (W ∪ inside H) (fun e => v ∈ e) ≤ powN n (520/1000))
    (hB : ((W ∪ inside H).card:ℝ) ≤ powN n (1520/1000)) :
    let m := fun U => ((pairs U ∩ W).card:ℝ)
    let S := R.powersetCard (b-1)
    2*(∑ U ∈ S, m U*(m U-1)) + (∑ U ∈ S \ clean (b-1) H R, m U) ≤
      (S.card:ℝ) * powN n (-1474/1000) := by
  intro m S
  refine (L80_m121 R (b-1) W H hd hp _ hΔ).trans ?_
  let A := (R.card.choose (b-1) : ℝ)
  have hn' := (L80_m41 hn).1
  have hpos : 0 ≤ A := Nat.cast_nonneg _
  have h₃ := L80_m125 hn h hR (Nat.sub_le b 1) (L80_m45 hn h).1
    (z := -2476/1000) (b' := 520/1000) hB (by norm_num) (by norm_num)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))
    h₃ (by unfold powN; positivity) (by unfold powN; positivity)).trans ?_
  dsimp only [S]
  rw [Finset.card_powersetCard]
  rw [show 2*powN n (1001/1000)*(3*(A*powN n (-2476/1000))) =
    A*(6*(powN n (1001/1000)*powN n (-2476/1000))) by ring]
  apply mul_le_mul_of_nonneg_left _ hpos
  rw [L80_m43 hn']
  exact L80_m50 hn (by norm_num) (by norm_num)
theorem L80_m133 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) :
    let c := b-1
    let V := nu M c
    let B := (r c : ℝ)
    let q := B/V
    let f := edgesIn c r
    let a := 2*(q*V*d c-f)/d M
    let δ := powN n (-998/1000)
    0 ≤ q ∧ q ≤ powN n (-538/1000) ∧ 2*q ≤ 1 ∧
      0 ≤ δ ∧ δ ≤ 1 ∧ -δ ≤ 2*a ∧ a ≤ 0 := by
  intro c V B q f a δ
  obtain ⟨_,hq,hq₀,_,_,_,ha⟩ := L80_m65 hn h hm u
  have h₂ := hq₀.trans (L80_m49 hn (y := -538/1000) (by norm_num))
  have h₃ : powN n 0 = 1 := Real.rpow_zero _
  refine ⟨hq,h₂,?_,by dsimp only [δ]; unfold powN; positivity,?_,ha⟩
  · refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact (L80_m50 hn (by norm_num) (show (-538:ℝ)/1000+1/1000 ≤ 0 by norm_num)).trans h₃.le
  · exact (L80_m49 hn (show (-998:ℝ)/1000 ≤ 0 by norm_num)).trans h₃.le
theorem L80_m134 (hn : cutoff ≤ n) {q D : ℝ} (hq : 0 ≤ q) (hq' : q ≤ powN n (-538/1000))
    (hd' : D ≤ powN n (1/1000)) :
    let δ := powN n (-998/1000)
    D*δ^2+4*q^2+(D*δ+q)*powN n (-997/1000)+powN n (-1474/1000) ≤
      8*powN n (-1076/1000) := by
  intro δ
  have hn' := (L80_m41 hn).1
  have hδ : 0 ≤ δ := by dsimp only [δ]; unfold powN; positivity
  have ht : 0 ≤ powN n (-997/1000) := by unfold powN; positivity
  have h₁ : D*δ^2 ≤ powN n (-1076/1000) := by
    refine (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans ?_
    dsimp only [δ]
    rw [sq,L80_m43 hn',L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₂ : q^2 ≤ powN n (-1076/1000) := by
    refine (pow_le_pow_left₀ hq hq' 2).trans ?_
    rw [sq,L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₃ : D*δ*powN n (-997/1000) ≤ powN n (-1076/1000) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' hδ) ht).trans ?_
    dsimp only [δ]
    rw [L80_m43 hn',L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₄ : q*powN n (-997/1000) ≤ powN n (-1076/1000) := by
    refine (mul_le_mul_of_nonneg_right hq' ht).trans ?_
    rw [L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₅ := L80_m49 hn (show (-1474:ℝ)/1000 ≤ -1076/1000 by norm_num)
  linarith only [h₁,h₂,h₃,h₄,h₅]
theorem L80_m135 (hn : cutoff ≤ n) {B : ℝ} (hB : B ≤ (n:ℝ)) :
    B*(8*powN n (-1076/1000)) ≤ eps n/100 := by
  have hn' := (L80_m41 hn).1
  have h₁ := L80_m43 hn' 1 (-1076/1000)
  rw [show powN n 1 = n from Real.rpow_one _] at h₁
  have h₂ := L80_m50 hn (a := 80) (x := 1+ -1076/1000) (y := -1/1000)
    (by norm_num) (by norm_num)
  have h₃ := L80_m56 hn (x := -1/1000) le_rfl
  rw [← h₁] at h₂
  have h₄ := mul_le_mul_of_nonneg_right hB
    (show 0 ≤ powN n (-1076/1000) by unfold powN; positivity)
  linarith only [h₂,h₃,h₄]
theorem L80_m136 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (W : Fam n) {R : Block n} (hr : R.card = M)
    (hd : Disjoint W (inside H)) (hp : ∀ e ∈ W ∪ inside H, e.card = 2)
    (hw : (W.card:ℝ) ≤ powN n (1001/1000))
    (hΔ : ∀ v : Fin n, num (W ∪ inside H) (fun e => v ∈ e) ≤ powN n (520/1000))
    (hB : ((W ∪ inside H).card:ℝ) ≤ powN n (1520/1000)) :
    let c := b-1
    let a := (2:ℝ)^(-d c)
    let q := (r c:ℝ)/nu M c
    let δ := powN n (-998/1000)
    let m := fun U => ((pairs U ∩ W).card:ℝ)
    let S := R.powersetCard c
    q*a*((S.card:ℝ)*(d c*δ^2+4*q^2) + (d c*δ+q)*(∑ i ∈ S, m i) +
      2*(∑ i ∈ S, m i*(m i-1)) + (∑ i ∈ S \ clean c H R, m i)) ≤ eps n/100 := by
  intro c a q δ m S
  have hR : 85*n ≤ 100*R.card := by rw [hr]; exact u.params.1
  have h₁ : (∑ U ∈ S, m U) ≤ (S.card:ℝ)*powN n (-997/1000) :=
    L80_m131 hn h hR W (fun e he => hp e (Finset.mem_union.mpr (.inl he))) hw
  have h₂ : 2*(∑ i ∈ S, m i*(m i-1)) + (∑ i ∈ S \ clean c H R, m i) ≤
      (S.card:ℝ) * powN n (-1474/1000) := L80_m132 hn h hR W hd hp hw hΔ hB
  obtain ⟨hq,hq',_,hδ,_⟩ := L80_m133 hn h hm u
  have h₃ := mul_le_mul_of_nonneg_left
    (L80_m134 hn hq hq' (L80_m122 hn h).2)
    (Nat.cast_nonneg (α := ℝ) S.card)
  have h₄ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ d c*δ+q from add_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) hq)
  have h₅ : q*a*(S.card:ℝ) = (r c:ℝ) := by
    have he : (S.card:ℝ)*a = nu M c := by
      dsimp only [S]
      rw [Finset.card_powersetCard,hr]
      rfl
    rw [mul_assoc,mul_comm a,he]
    exact (L80_m65 hn h hm u).2.2.2.1
  refine le_trans ?_ (L80_m135 hn (L80_m48 hn h u).1)
  change _ ≤ (r c:ℝ)*(8*powN n (-1076/1000))
  rw [← h₅,mul_assoc (q*a)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hq (by dsimp only [a]; positivity))
  change (S.card:ℝ)*(d c*δ^2+4*q^2+(d c*δ+q)*powN n (-997/1000)+powN n (-1474/1000)) ≤
    (S.card:ℝ)*(8*powN n (-1076/1000)) at h₃
  linarith only [h₂,h₃,h₄]
theorem L80_m137 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) {R T : Block n} (hr : R.card = M) (ht : T.card = M)
    {P Q : Fam n} (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r) :
    let c := b-1
    let V := nu M c
    let q := (r c:ℝ)/V
    let a := 2*(q*V*d c-edgesIn c r)/d M
    let t₀ := q*V*d c/d M
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let X := clean c H R
    let Y := clean c H T
    let x := fun e => (if e ∈ free H R then a else 0) + (if e ∈ free H T then a else 0)
    let p := fun i => Real.exp (x i)/(1+Real.exp (x i))
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let A := fun S => (clean c H S).card/pwr (c.choose 2)
    q*(A R+A T) - q^2*(V+nu (R ∩ T).card c) +
      t₀*(((W ∩ pairs R).card:ℝ)+(W ∩ pairs T).card + a*(d M + d (R ∩ T).card)) -
      eps n/50 ≤
    ∑ U ∈ X ∪ Y, if (pairs U ∩ W).card ≤ 1 then
      (1-Real.exp (-t U))*allOn p (pairs U \ W) else 0 := by
  intro c V q a t₀ W X Y x p t A
  obtain ⟨hd,hpair,hw,hΔ,hB⟩ := L80_m130 hn h u hp hq
  obtain ⟨hq₀,_,hq₁,hδ,hδ',hlo,hhi⟩ := L80_m133 hn h hm u
  have h₁ := L80_m136 hn h hm u W hr hd hpair hw hΔ hB
  have h₂ := L80_m136 hn h hm u W ht hd hpair hw hΔ hB
  refine le_trans ?_ (L80_m112 c H W R T hr ht (L80_m46 hn h).1
    (L80_m47 hn M u.params.1).2 a (powN n (-998/1000)) q hlo hhi hδ hδ' hq₀ hq₁)
  apply sub_le_sub_left
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))
theorem L80_m138 (c : ℕ) (H P : Fam n) (R : Block n) (hp : disj P) :
    countIn c P R ≤ ((clean c H R ∩ P).card:ℝ) + Ipair H P := by
  let S := @Finset.filter _ (fun U : Block n => U.card = c ∧ U ⊆ R)
    (fun _ => Classical.propDecidable _) P
  let X := clean c H R
  have hmem {U} (h : U ∈ S) : U ∈ P ∧ U.card = c ∧ U ⊆ R := by
    simpa only [S,Finset.mem_filter] using h
  have hs : S ∩ X ⊆ X ∩ P := by
    intro U hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr ⟨h₂,(hmem h₁).1⟩
  have hbad : ∀ U ∈ S \ X, ∃ e ∈ pairs U, e ∈ inside H := by
    intro U hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨_,h₃,h₄⟩ := hmem h₁
    apply Finset.not_disjoint_iff.mp
    exact fun h₅ => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨h₄,h₃⟩,h₅⟩)
  choose! f hf hg using hbad
  have hm {U} (h : U ∈ S \ X) : U ∈ P := (hmem (Finset.mem_sdiff.mp h).1).1
  have hcard : (S \ X).card ≤ (inside H ∩ inside P).card := by
    apply Finset.card_le_card_of_injOn f
    · intro U hu
      exact Finset.mem_inter.mpr ⟨hg U hu,Finset.mem_biUnion.mpr ⟨U,hm hu,hf U hu⟩⟩
    · intro U hu V hv huv
      obtain ⟨h₁,h₂⟩ := Finset.mem_powersetCard.mp (hf U hu)
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (f U).card)
      have h₃ : f U ∈ pairs V := huv.symm ▸ hf V hv
      by_contra h'
      exact Finset.disjoint_left.mp (hp (hm hu) (hm hv) h') (h₁ hi)
        ((Finset.mem_powersetCard.mp h₃).1 hi)
  change (S.card:ℝ) ≤ ((X ∩ P).card:ℝ) + ((inside H ∩ inside P).card:ℝ)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  have h₁ := Finset.card_sdiff_add_card_inter S X
  have h₂ := Finset.card_le_card hs
  omega
theorem L80_m139 (c : ℕ) (hc : 2 ≤ c) (H P Q : Fam n) (R : Block n) :
    (((clean c H R ∩ P) ∩ (clean c H R ∩ Q)).card:ℝ) ≤ bigJ c P Q := by
  unfold bigJ num
  apply Nat.cast_le.mpr
  let D := @Finset.filter _ (fun uv : Block n × Block n => 3*c < 4*(uv.1 ∩ uv.2).card)
    (fun _ => Classical.propDecidable _) (P ×ˢ Q)
  have hmem (uv : Block n × Block n) : uv ∈ D ↔
      (uv.1 ∈ P ∧ uv.2 ∈ Q) ∧ 3*c < 4*(uv.1 ∩ uv.2).card := by
    simp only [D,Finset.mem_filter,Finset.mem_product]
  apply Finset.card_le_card_of_injOn (fun U => (U,U))
  · intro U hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
    obtain ⟨h₃,h₄⟩ := Finset.mem_inter.mp h₁
    have h₅ := (Finset.mem_inter.mp h₂).2
    have h₆ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₃).1).2
    refine (hmem (U,U)).mpr ⟨⟨h₄,h₅⟩,?_⟩
    change 3*c < 4*(U ∩ U).card
    rw [Finset.inter_self,h₆]
    omega
  · intro U _ V _ h
    exact congrArg Prod.fst h
theorem L80_m140 (c : ℕ) (hc : 2 ≤ c) (H P Q : Fam n) (R : Block n)
    (hp : disj P) (hq : disj Q) :
    countIn c P R + countIn c Q R - (Ipair H P + Ipair H Q) - bigJ c P Q ≤
      ((clean c H R ∩ (P ∪ Q)).card:ℝ) := by
  let X := clean c H R
  have h₁ : (X ∩ P) ∪ (X ∩ Q) = X ∩ (P ∪ Q) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have h₂ := congrArg (fun j : ℕ => (j:ℝ)) (Finset.card_union_add_card_inter (X ∩ P) (X ∩ Q))
  rw [h₁] at h₂
  simp only [Nat.cast_add,X] at h₂
  linarith only [h₂,L80_m138 c H P R hp,L80_m138 c H Q R hq,L80_m139 c hc H P Q R]
theorem L80_m141 (c : ℕ) (hc : 2 ≤ c) {R : Block n} {P : Fam n}
    (hp : P ∈ shapes R K c r) (T : Block n) :
    countIn c P R = (r c:ℝ) ∧ countIn c P T ≤ (r c:ℝ) := by
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  have h₁ := hp.2 c (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  unfold countIn num
  rw [← h₁]
  constructor
  · congr 2
    ext U
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · intro h
      refine ⟨h.1,h.2,?_⟩
      rw [← hp.1.2.1]
      exact fun _ h' => Finset.mem_biUnion.mpr ⟨U,h.1,h'⟩
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro U hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1,hu.2.1⟩
theorem L80_m142 {X Y : Fam n} (D : Fam n) (q : ℝ) (hq : 0 ≤ q) (hq' : 2*q ≤ 1) :
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    (1-2*q)*q*(((X ∩ D).card:ℝ)+(Y ∩ D).card) ≤ ∑ i ∈ D, (1-Real.exp (-t i)) := by
  intro t
  have h₁ : (∑ i ∈ D, t i) = q*(((X ∩ D).card:ℝ)+(Y ∩ D).card) := by
    have h := L80_m26 D X Y (1:ℝ) (fun _ => 1)
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul,one_mul] at h
    dsimp only [t]
    rw [← Finset.mul_sum,h,Finset.inter_comm X,Finset.inter_comm Y]
  rw [mul_assoc,← h₁,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  have ht : 0 ≤ t i ∧ t i ≤ 2*q := L80_m101 X Y i hq
  have h₂ := ht.2.trans hq'
  have h₃ := (L80_m92 (t i) ht.1 h₂).2.2
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (t i))
  have h₅ := mul_le_mul_of_nonneg_right ht.2 ht.1
  linarith only [h₃,h₄,h₅,sq_nonneg (t i)]
theorem L80_m143 (hn : cutoff ≤ n) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ powN n (-817/1000)) :
    4*q*powN n (55/100) + 8*q^2*(n:ℝ) ≤ eps n/100 := by
  have hn' := (L80_m41 hn).1
  have h₁ : q*powN n (55/100) ≤ powN n (-2/1000) := by
    refine (mul_le_mul_of_nonneg_right hq' (by unfold powN; positivity)).trans ?_
    rw [L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₂ : q^2*(n:ℝ) ≤ powN n (-2/1000) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hq' 2) (Nat.cast_nonneg _)).trans ?_
    have h := L80_m43 hn' (-817/1000 + -817/1000) 1
    rw [show powN n 1 = n from Real.rpow_one _] at h
    rw [sq,L80_m43 hn',h]
    exact L80_m49 hn (by norm_num)
  have h₃ := (L80_m50 hn (a := 120) (x := -2/1000) (y := -1/1000)
    (by norm_num) (by norm_num)).trans (L80_m56 hn le_rfl)
  linarith only [h₁,h₂,h₃]
theorem L80_m144 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) {R T : Block n} {P Q : Fam n}
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (ha : admB b H P) (hb : admB b H Q) :
    let c := b-1
    let B := (r c:ℝ)
    let q := B/nu M c
    let X := clean c H R
    let Y := clean c H T
    let D := (X ∪ Y) ∩ (P ∪ Q)
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    q*(2*B + (countIn c P T + countIn c Q R))-2*q*bigJ c P Q - eps n/100 ≤
      ∑ i ∈ D, (1-Real.exp (-t i)) := by
  intro c B q X Y D t
  have hc := (L80_m46 hn h).1
  have h₁ := L80_m140 c hc H P Q R (L80_m17 hp).1 (L80_m17 hq).1
  have h₂ := L80_m140 c hc H P Q T (L80_m17 hp).1 (L80_m17 hq).1
  obtain ⟨hR,hT'⟩ := L80_m141 c hc hp T
  obtain ⟨hT,hR'⟩ := L80_m141 c hc hq R
  have h₃ : X ∩ D = X ∩ (P ∪ Q) := by
    ext i
    simp only [D,Finset.mem_inter,Finset.mem_union]
    tauto
  have h₄ : Y ∩ D = Y ∩ (P ∪ Q) := by
    ext i
    simp only [D,Finset.mem_inter,Finset.mem_union]
    tauto
  let A := 2*B + (countIn c P T + countIn c Q R)
  let J := bigJ c P Q
  let L₀ := powN n (55/100)
  have hs : A-2*J-4*L₀ ≤ ((X ∩ D).card:ℝ)+(Y ∩ D).card := by
    rw [h₃,h₄]
    dsimp only [A,B,X,Y,J,L₀,c] at *
    linarith only [h₁,h₂,hR,hT,ha.2.1,hb.2.1]
  have hh : A ≤ 4*n := by
    dsimp only [A,B,c] at *
    linarith only [hT',hR',(L80_m48 hn h u).1]
  obtain ⟨hq₀,_,hq₁,_⟩ := L80_m133 hn h hm u
  have hq₀' : 0 ≤ q := hq₀
  have hq₁' : 2*q ≤ 1 := hq₁
  have he : 4*q*L₀+8*q^2*(n:ℝ) ≤ eps n/100 :=
    L80_m143 hn hq₀ ((L80_m65 hn h hm u).2.2.1)
  have hj : 0 ≤ J := Nat.cast_nonneg _
  have hl : 0 ≤ L₀ := by unfold L₀ powN; positivity
  refine le_trans ?_ (L80_m142 (X := X) (Y := Y) D q hq₀' hq₁')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr hq₁') hq₀'))
  change q*A-2*q*J-eps n/100 ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg q),
    mul_nonneg (sq_nonneg q) hj,mul_nonneg (sq_nonneg q) hl]
theorem L80_m145 (c : ℕ) (H : Fam n) (R T : Block n) {i : Block n}
    (hi : i ∈ clean c H R ∪ clean c H T) :
    i.card = c ∧ Disjoint (pairs i) (inside H) := by
  rcases Finset.mem_union.mp hi with h | h <;>
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2,(Finset.mem_filter.mp h).2⟩
theorem L80_m146 (c : ℕ) (hc : 4 ≤ c) (H P Q : Fam n) (R T : Block n) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let S := clean c H R ∪ clean c H T
    let D := S ∩ (P ∪ Q)
    (∀ i ∈ D, pairs i ⊆ W) ∧ Disjoint D (S.filter fun i => (pairs i ∩ W).card ≤ 1) := by
  intro W S D
  have hs (i) (hi : i ∈ D) : pairs i ⊆ W := by
    obtain ⟨hs',hp⟩ := Finset.mem_inter.mp hi
    intro e he
    have hn := Finset.disjoint_left.mp (L80_m145 c H R T hs').2 he
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i,h,he⟩,hn⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i,h,he⟩,hn⟩))
  refine ⟨hs,Finset.disjoint_left.mpr ?_⟩
  intro i hi hf
  obtain ⟨hi',hl⟩ := Finset.mem_filter.mp hf
  rw [Finset.inter_eq_left.mpr (hs i hi),pairs,Finset.card_powersetCard,
    (L80_m145 c H R T hi').1] at hl
  have h₂ := (Nat.choose_le_choose 2 hc).trans hl
  exact absurd h₂ (by decide)
theorem L80_m147 (c : ℕ) (hc : c ≠ 2) (H : Fam n) (R T : Block n)
    (p t : Block n → ℝ) :
    let S := clean c H R ∪ clean c H T
    let p' := fun i => if i ∈ S then 1-Real.exp (-t i) else p i
    (∀ U : Fam n, (∀ e ∈ U, e.card = 2) → allOn p' U = allOn p U) ∧
    (∀ i ∈ S, ∀ U : Fam n, (∀ e ∈ U, e.card = 2) →
      allOn p' (insert i U) = (1-Real.exp (-t i))*allOn p U) := by
  intro S p'
  have h (U : Fam n) (hu : ∀ e ∈ U, e.card = 2) : allOn p' U = allOn p U := by
    refine Finset.prod_congr rfl ?_
    intro e he
    have hn : e ∉ S := fun h' => hc ((L80_m145 c H R T h').1.symm.trans (hu e he))
    exact if_neg hn
  refine ⟨h,?_⟩
  intro i hi U hu
  have hn : i ∉ U := fun h' => hc ((L80_m145 c H R T hi).1.symm.trans (hu i h'))
  have he : p' i = 1-Real.exp (-t i) := if_pos hi
  rw [← h U hu,← he]
  exact Finset.prod_insert hn
theorem L80_m148 (c : ℕ) (hc : 4 ≤ c) (H P Q : Fam n) (R T : Block n)
    (p t : Block n → ℝ) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let S := clean c H R ∪ clean c H T
    let p' := fun i => if i ∈ S then 1-Real.exp (-t i) else p i
    let D := S ∩ (P ∪ Q)
    let A := D ∪ S.filter (fun i => (pairs i ∩ W).card ≤ 1)
    (∑ i ∈ A, allOn p' (insert i (pairs i \ W))) =
      (∑ i ∈ D, (1-Real.exp (-t i))) + (∑ i ∈ S, if (pairs i ∩ W).card ≤ 1 then
        (1-Real.exp (-t i))*allOn p (pairs i \ W) else 0) := by
  intro W S p' D A
  obtain ⟨hd,hdis⟩ := L80_m146 c hc H P Q R T
  have hf (i) (hi : i ∈ S) : allOn p' (insert i (pairs i \ W)) =
      (1-Real.exp (-t i))*allOn p (pairs i \ W) :=
    (L80_m147 c (by omega) H R T p t).2 i hi _
      (fun _ he => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2)
  dsimp only [A]
  rw [Finset.sum_union hdis,← Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hh : pairs i \ W = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (hd i hi)
    rw [hf i (Finset.mem_inter.mp hi).1,hh]
    simp [allOn]
  · exact Finset.sum_congr rfl fun i hi => hf i (Finset.mem_filter.mp hi).1
theorem L80_m149 (W S H Z : Fam n)
    (hs : ∀ i ∈ S, i ∈ Z → ¬pairs i ⊆ Z ∪ W ∪ inside H) :
    ∀ i ∈ S, ¬insert i (pairs i \ W) ⊆ Z := by
  intro i hi hf
  apply hs i hi (hf (Finset.mem_insert_self _ _))
  intro e he
  refine Finset.mem_union.mpr (.inl ?_)
  by_cases hw : e ∈ W
  · exact Finset.mem_union.mpr (.inr hw)
  · exact Finset.mem_union.mpr (.inl (hf (Finset.mem_insert.mpr
      (.inr (Finset.mem_sdiff.mpr ⟨he,hw⟩)))))
theorem L80_m150 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) {R T : Block n} (hr : R.card = M) (ht : T.card = M)
    {P Q : Fam n} (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (ha : admB b H P) (hb : admB b H Q) :
    let c := b-1
    let V := nu M c
    let B := (r c:ℝ)
    let q := B/V
    let a := 2*(q*V*d c-edgesIn c r)/d M
    let t₀ := q*V*d c/d M
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let X := clean c H R
    let Y := clean c H T
    let x := fun e => (if e ∈ free H R then a else 0) + (if e ∈ free H T then a else 0)
    let p := fun i => Real.exp (x i)/(1+Real.exp (x i))
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let p' := fun i => if i ∈ X ∪ Y then 1-Real.exp (-t i) else p i
    let A := fun S => (clean c H S).card/pwr (c.choose 2)
    let D := ((X ∪ Y) ∩ (P ∪ Q)) ∪ (X ∪ Y).filter (fun i => (pairs i ∩ W).card ≤ 1)
    q*(A R+A T) - q^2*(V+nu (R ∩ T).card c) +
      t₀*(((W ∩ pairs R).card:ℝ)+(W ∩ pairs T).card + a*(d M + d (R ∩ T).card)) +
      q*(2*B + (countIn c P T + countIn c Q R))-2*q*bigJ c P Q - 3*eps n/100 ≤
    ∑ i ∈ D, allOn p' (insert i (pairs i \ W)) := by
  intro c V B q a t₀ W X Y x p t p' A D
  let U := ((W ∩ pairs R).card:ℝ)+(W ∩ pairs T).card
  have h₁ : q*(A R+A T) - q^2*(V+nu (R ∩ T).card c) +
      t₀*(U+a*(d M + d (R ∩ T).card)) - eps n/50 ≤
      ∑ i ∈ X ∪ Y, if (pairs i ∩ W).card ≤ 1 then
        (1-Real.exp (-t i))*allOn p (pairs i \ W) else 0 :=
    L80_m137 hn h hm u hr ht hp hq
  have h₂ : q*(2*B + (countIn c P T + countIn c Q R))-2*q*bigJ c P Q - eps n/100 ≤
      ∑ i ∈ (X ∪ Y) ∩ (P ∪ Q), (1-Real.exp (-t i)) :=
    L80_m144 hn h hm u hp hq ha hb
  refine le_trans ?_ (L80_m148 c (L80_m122 hn h).1 H P Q R T p t).ge
  refine le_trans ?_ (add_le_add h₂ h₁)
  dsimp only [U]
  apply le_of_eq
  ring
theorem L80_m151 (p : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) (U : Fam n) :
    0 ≤ allOn p U ∧ allOn p U ≤ fair U ∧
      allOn p U * (1-allOn p U) ≤ fair U * (1-fair U) := by
  have h₁ := (L80_m73 p (fun i => ⟨(hp i).1, by linarith only [(hp i).2]⟩) U).1
  have h₂ : allOn p U ≤ fair U := by
    rw [L80_m87]
    exact Finset.prod_le_prod (fun i _ => (hp i).1) (fun i _ => (hp i).2)
  refine ⟨h₁,h₂,?_⟩
  rw [L80_m87] at h₂ ⊢
  induction U using Finset.induction_on with
  | empty => simp [allOn]
  | @insert e U he _ =>
    have h₃ := (L80_m73 (fun _ : Block n => (1/2:ℝ))
      (fun _ => ⟨by norm_num,by norm_num⟩) U).2
    unfold allOn at h₃
    have h₄ : (∏ _ ∈ insert e U, (1/2:ℝ)) ≤ 1/2 := by
      rw [Finset.prod_insert he]
      linarith only [h₃]
    have h₅ : 0 ≤ 1-(∏ _ ∈ insert e U, (1/2:ℝ))-allOn p (insert e U) := by
      linarith only [h₂,h₄]
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) h₅]
theorem L80_m152 (p : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) (U V : Fam n) :
    0 ≤ allOn p (U ∪ V) - allOn p U * allOn p V ∧
    allOn p (U ∪ V) - allOn p U * allOn p V ≤ fair (U ∪ V)-fair U*fair V := by
  let z := fun _ : Block n => (1/2:ℝ)
  have hf (A : Fam n) : fair A = allOn z A := L80_m87 A
  have h (A : Fam n) := L80_m73 p (fun e => ⟨(hp e).1,by linarith only [(hp e).2]⟩) A
  rw [L80_m88,hf,hf,hf,L80_m88]
  refine ⟨mul_nonneg (h _).1 (sub_nonneg.mpr (h _).2),?_⟩
  have hs : U ∩ V ⊆ U ∪ V := fun _ he => Finset.mem_union.mpr (.inl (Finset.mem_inter.mp he).1)
  have he (f : Block n → ℝ) : allOn f (U ∪ V) =
      allOn f ((U ∪ V) \ (U ∩ V))*allOn f (U ∩ V) := (Finset.prod_sdiff hs).symm
  have ha := (L80_m151 p hp ((U ∪ V) \ (U ∩ V))).2.1
  have hb := (L80_m151 p hp (U ∩ V)).2.2
  rw [hf] at ha hb
  rw [he p,he z,mul_assoc,mul_assoc]
  exact mul_le_mul ha hb (mul_nonneg (h _).1 (sub_nonneg.mpr (h _).2))
    ((h _).1.trans ha)
theorem L80_m153 (U V : Fam n) :
    0 ≤ fair (U ∪ V) - fair U * fair V ∧
    ((U ∩ V).card ≤ 1 → fair (U ∪ V) - fair U * fair V =
      ((U ∩ V).card:ℝ)*fair U*fair V) := by
  let z := fun _ : Block n => (1/2:ℝ)
  have hf (A : Fam n) : fair A = allOn z A := L80_m87 A
  constructor
  · rw [hf,hf,hf]
    exact (L80_m152 z (fun _ => ⟨by norm_num,le_rfl⟩) U V).1
  intro h
  have he : fair (U ∪ V) * fair (U ∩ V) = fair U * fair V := by
    simp only [L80_m87]
    exact Finset.prod_union_inter
  have h' : fair (U ∩ V) = 1 / pwr (U ∩ V).card := rfl
  rw [h'] at he
  rcases (show (U ∩ V).card = 0 ∨ (U ∩ V).card = 1 by omega) with h₀ | h₀ <;>
    rw [h₀] at he ⊢ <;> norm_num [pwr] at he ⊢ <;> linarith only [he]
theorem L80_m154 (x : Block n → ℝ) (hx : ∀ e, x e ≤ 0) :
    let p := fun e => Real.exp (x e)/(1+Real.exp (x e))
    ∀ e, 0 ≤ p e ∧ p e ≤ 1/2 := by
  intro p e
  refine ⟨(L80_m14 _).1.le,?_⟩
  dsimp only [p]
  rw [div_le_iff₀ (by positivity)]
  linarith only [Real.exp_le_one_iff.mpr (hx e)]
theorem L80_m155 (b : ℕ) (H : Fam n) (R T : Block n)
    (hc : b-1 ≠ 2) (p t : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2)
    (i : Block n) (hi : i ∈ clean (b-1) H R ∪ clean (b-1) H T) (ht : 0 ≤ t i)
    (U : Block n) :
    let S := clean (b-1) H R ∪ clean (b-1) H T
    let p' := fun j => if j ∈ S then 1-Real.exp (-t j) else p j
    let A := pairs i
    let B := free H U
    allOn p' (insert i A ∪ B) - allOn p' (insert i A) * allOn p' B ≤
      t i*(fair (A ∪ B) - fair A * fair B) := by
  intro S p' A B
  obtain ⟨h₀,h₁⟩ := L80_m147 (b-1) hc H R T p t
  have ha (e) (he : e ∈ A) : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  have hb (e) (he : e ∈ B) : e.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  have hab (e) (he : e ∈ A ∪ B) : e.card = 2 := by
    rcases Finset.mem_union.mp he with h | h
    · exact ha e h
    · exact hb e h
  have htp : 1-Real.exp (-t i) ≤ t i := by linarith only [Real.add_one_le_exp (-t i)]
  rw [Finset.insert_union,h₁ i hi _ hab,h₁ i hi _ ha,h₀ _ hb,mul_assoc,← mul_sub]
  exact mul_le_mul htp (L80_m152 p hp A B).2 (L80_m152 p hp A B).1 ht
theorem L80_m156 (b : ℕ) (H : Fam n) (R T : Block n)
    (hc : b-1 ≠ 2) (p : Block n → ℝ) (q : ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2)
    (hq : 0 ≤ q) (I : Fam n) (F : Block n → Fam n)
    (hi : I ⊆ clean (b-1) H R ∪ clean (b-1) H T)
    (hf : ∀ i ∈ I, F i ⊆ ordinary b H) :
    let X := clean (b-1) H R
    let Y := clean (b-1) H T
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let p' := fun j => if j ∈ X ∪ Y then 1-Real.exp (-t j) else p j
    let E := fun i => insert i (pairs i)
    (∑ i ∈ I, ∑ U ∈ F i, (allOn p' (E i ∪ free H U)-allOn p' (E i)*allOn p' (free H U))) ≤
      q*(centerB b H R+centerB b H T) := by
  intro X Y t p' E
  let C := fun i U => fair (pairs i ∪ free H U) - fair (pairs i) * fair (free H U)
  let k := fun i => ∑ U ∈ ordinary b H, C i U
  have ht (i) : 0 ≤ t i := (L80_m101 X Y i hq).1
  have hk (i) : 0 ≤ k i := Finset.sum_nonneg fun _ _ => (L80_m153 _ _).1
  have h₁ : (∑ i ∈ X ∪ Y, t i*k i) = q*(centerB b H R + centerB b H T) := by
    have h := L80_m26 (X ∪ Y) X Y (1:ℝ) k
    rw [Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right,one_mul] at h
    dsimp only [t]
    simp_rw [mul_assoc,← Finset.mul_sum,h]
    rfl
  rw [← h₁]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun i _ _ => mul_nonneg (ht i) (hk i)))
  refine Finset.sum_le_sum ?_
  intro i hii
  refine le_trans (b := ∑ U ∈ F i, t i*C i U) (Finset.sum_le_sum fun U _ =>
    L80_m155 b H R T hc p t hp i (hi hii) (ht i) U) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (hf i hii) (fun _ _ _ => (L80_m153 _ _).1)) (ht i)
theorem L80_m157 (c : ℕ) (H : Fam n) (R T : Block n)
    (hc : c ≠ 2) (p t : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2)
    (i j : Block n) (hi : i ∈ clean c H R ∪ clean c H T) (hj : j ∈ clean c H R ∪ clean c H T)
    (hne : i ≠ j) (hti : 0 ≤ t i) (htj : 0 ≤ t j) (h₁ : (pairs i ∩ pairs j).card ≤ 1) :
    let S := clean c H R ∪ clean c H T
    let p' := fun v => if v ∈ S then 1-Real.exp (-t v) else p v
    let E := fun k => insert k (pairs k)
    let a := (2:ℝ)^(-d c)
    allOn p' (E i ∪ E j) - allOn p' (E i) * allOn p' (E j) ≤
      ((pairs i ∩ pairs j).card:ℝ)*(t i*a)*(t j*a) := by
  intro S p' E a
  obtain ⟨_,hg⟩ := L80_m147 c hc H R T p t
  have ha (e) (he : e ∈ pairs i) : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  have hb (e) (he : e ∈ pairs j) : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  have hab (e) (he : e ∈ pairs i ∪ pairs j) : e.card = 2 := by
    rcases Finset.mem_union.mp he with h | h
    · exact ha e h
    · exact hb e h
  have hn : i ∉ insert j (pairs i ∪ pairs j) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hne h
    · exact hc ((L80_m145 c H R T hi).1.symm.trans (hab i h))
  have hl : allOn p' (E i ∪ E j) =
      (1-Real.exp (-t i))*((1-Real.exp (-t j))*allOn p (pairs i ∪ pairs j)) := by
    have he : p' i = 1-Real.exp (-t i) := if_pos hi
    dsimp only [E]
    rw [Finset.insert_union,Finset.union_insert,← hg j hj _ hab,← he]
    exact Finset.prod_insert hn
  have hf (u) (hu : u ∈ S) : fair (pairs u) = a := by
    rw [fair,pairs,Finset.card_powersetCard,(L80_m145 c H R T hu).1]
    dsimp only [a,d,pwr]
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,one_div]
  have h₂ := L80_m152 p hp (pairs i) (pairs j)
  have h₃ := (L80_m153 (pairs i) (pairs j)).2 h₁
  rw [hf i hi,hf j hj] at h₂ h₃
  have ht (k) (hk : 0 ≤ t k) : 0 ≤ 1-Real.exp (-t k) ∧ 1-Real.exp (-t k) ≤ t k :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk)),
      by linarith only [Real.add_one_le_exp (-t k)]⟩
  have h₄ := mul_le_mul (ht i hti).2 (ht j htj).2 (ht j htj).1 hti
  have h₅ := mul_le_mul h₄ (h₂.2.trans h₃.le) h₂.1 (mul_nonneg hti htj)
  rw [hl]
  dsimp only [E]
  rw [hg i hi _ ha,hg j hj _ hb]
  linarith only [h₅]
theorem L80_m158 {α : Type} [DecidableEq α] (S : Finset α) (F : α → Finset α)
    (C G : α → α → ℝ) (hF : ∀ i ∈ S, F i ⊆ S)
    (ho : ∀ i ∈ S, ∀ j ∈ F i, i ∉ F j) (hs : ∀ i j, G i j = G j i)
    (hp : ∀ i j, 0 ≤ G i j) (hc : ∀ i ∈ S, ∀ j ∈ F i, C i j ≤ G i j) :
    (∑ i ∈ S, ∑ j ∈ F i, C i j) ≤ (∑ i ∈ S, ∑ j ∈ S, G i j)/2 := by
  let f := fun i j => if j ∈ F i then C i j else 0
  have h₁ (i) (hi : i ∈ S) : (∑ j ∈ F i, C i j) = ∑ j ∈ S, f i j := by
    dsimp only [f]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hF i hi)]
  have h₂ : (∑ i ∈ S, ∑ j ∈ S, (f i j + f j i)) ≤ (∑ i ∈ S, ∑ j ∈ S, G i j) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    dsimp only [f]
    by_cases h : j ∈ F i
    · rw [if_pos h,if_neg (ho i hi j h),add_zero]
      exact hc i hi j h
    · rw [if_neg h,zero_add,hs i j]
      split
      · rename_i h'
        exact hc j hj i h'
      · exact hp _ _
  have h₃ : (∑ i ∈ S, ∑ j ∈ S, f j i) = ∑ i ∈ S, ∑ j ∈ S, f i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,h₃] at h₂
  rw [Finset.sum_congr rfl h₁]
  linarith only [h₂]
theorem L80_m159 (S : Fam n) (w : Block n → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ((pairs i ∩ pairs j).card:ℝ)*w i*w j) =
    ∑ e ∈ pairs (Finset.univ : Block n), (∑ i ∈ S with e ∈ pairs i, w i)^2 := by
  let B := pairs (Finset.univ : Block n)
  let f := fun e i => if e ∈ pairs i then w i else 0
  have h (i j : Block n) : ((pairs i ∩ pairs j).card:ℝ)*w i*w j =
      ∑ e ∈ B, f e i*f e j := by
    have h₁ (e) : f e i*f e j = if e ∈ pairs i ∩ pairs j then w i*w j else 0 := by
      by_cases hi : e ∈ pairs i <;> by_cases hj : e ∈ pairs j <;>
        simp [f,Finset.mem_inter,hi,hj]
    have h₂ : pairs i ∩ pairs j ⊆ B := fun e he =>
      Finset.powersetCard_mono (Finset.subset_univ i) (Finset.mem_inter.mp he).1
    simp_rw [h₁]
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr h₂,Finset.sum_const,
      nsmul_eq_mul,mul_assoc]
  have h' (i : Block n) : (∑ j ∈ S, ((pairs i ∩ pairs j).card:ℝ)*w i*w j) =
      ∑ e ∈ B, ∑ j ∈ S, f e i*f e j := by
    simp_rw [h i]
    exact Finset.sum_comm
  simp_rw [h']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [sq,Finset.sum_filter,Finset.sum_mul_sum]
theorem L80_m160 (R T : Block n) (H : Fam n) (c : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (e : Block n) :
    let X := clean c H R
    let Y := clean c H T
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let a := (2:ℝ)^(-d c)
    let u := fun S : Block n => ∑ U ∈ S.powersetCard c with e ∈ pairs U, q*a
    (∑ i ∈ X ∪ Y with e ∈ pairs i, t i*a)^2 ≤ (u R+u T)^2 := by
  intro X Y t a u
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have ht (i) : 0 ≤ t i := (L80_m101 X Y i hq).1
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) ha)
  let D := (X ∪ Y).filter fun i => e ∈ pairs i
  have h₀ : (∑ i ∈ D, t i*a) =
      (∑ i ∈ D ∩ X, q*a)+(∑ i ∈ D ∩ Y, q*a) := by
    have h := L80_m26 D X Y q (fun _ => a)
    have ht' (i) : t i = (if i ∈ X then q else 0)+(if i ∈ Y then q else 0) := by
      dsimp only [t]
      split <;> split <;> ring
    simp only [← ht',mul_add,Finset.mul_sum] at h
    exact h
  refine h₀.le.trans (add_le_add ?_ ?_)
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg hq ha)
    intro i hi
    obtain ⟨hd,hx⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hd).2⟩
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg hq ha)
    intro i hi
    obtain ⟨hd,hy⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hd).2⟩
theorem L80_m161 (c : ℕ) (hc : 2 ≤ c) (hc' : c ≠ 2) (H : Fam n) (R T : Block n)
    (hr : R.card = M) (ht : T.card = M) (hd : 0 < d M)
    (p : Block n → ℝ) (q : ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) (hq : 0 ≤ q)
    (F : Block n → Fam n)
    (hF : ∀ i ∈ clean c H R ∪ clean c H T, F i ⊆ clean c H R ∪ clean c H T)
    (ho : ∀ i ∈ clean c H R ∪ clean c H T, ∀ j ∈ F i, i ∉ F j)
    (h₁ : ∀ i ∈ clean c H R ∪ clean c H T, ∀ j ∈ F i, (pairs i ∩ pairs j).card ≤ 1) :
    let X := clean c H R
    let Y := clean c H T
    let t := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let p' := fun j => if j ∈ X ∪ Y then 1-Real.exp (-t j) else p j
    let E := fun i => insert i (pairs i)
    let t₀ := q*nu M c*d c/d M
    (∑ i ∈ X ∪ Y, ∑ j ∈ F i, (allOn p' (E i ∪ E j) - allOn p' (E i)*allOn p' (E j))) ≤
      t₀^2*(d M+d (R ∩ T).card) := by
  intro X Y t p' E t₀
  let w := fun i => t i*(2:ℝ)^(-d c)
  let G := fun i j => ((pairs i ∩ pairs j).card:ℝ)*w i*w j
  have h₀ (i) : 0 ≤ t i := (L80_m101 X Y i hq).1
  have hw (i) : 0 ≤ w i := mul_nonneg (h₀ i) (by positivity)
  have hg (i j) : 0 ≤ G i j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) (hw j)
  have hs (i j) : G i j = G j i := by
    dsimp only [G]
    rw [Finset.inter_comm]
    ring
  have hne (i) (hi : i ∈ X ∪ Y) (j) (hj : j ∈ F i) : i ≠ j := by
    rintro rfl
    exact ho i hi i hj hj
  refine (L80_m158 (X ∪ Y) F _ G hF ho hs hg (fun i hi j hj =>
    L80_m157 c H R T hc' p t hp i j hi (hF i hi hj) (hne i hi j hj)
      (h₀ i) (h₀ j) (h₁ i hi j hj))).trans ?_
  dsimp only [G]
  rw [L80_m159,Finset.sum_div]
  refine le_trans ?_ (L80_m100 R T hr ht c hc hd q).le
  exact Finset.sum_le_sum fun e _ => div_le_div_of_nonneg_right
    (L80_m160 R T H c q hq e) (by norm_num)
theorem L80_m162 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) {R T : Block n} (hr : R.card = M) (ht : T.card = M)
    {P Q : Fam n} (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (ha : admB b H P) (hb : admB b H Q)
    (J G : Block n → Fam n)
    (hj : ∀ i ∈ clean (b-1) H R ∪ clean (b-1) H T, J i ⊆ ordinary b H)
    (hg : ∀ i ∈ clean (b-1) H R ∪ clean (b-1) H T, G i ⊆ clean (b-1) H R ∪ clean (b-1) H T)
    (ho : ∀ i ∈ clean (b-1) H R ∪ clean (b-1) H T, ∀ j ∈ G i, i ∉ G j)
    (hi : ∀ i ∈ clean (b-1) H R ∪ clean (b-1) H T, ∀ j ∈ G i, (pairs i ∩ pairs j).card ≤ 1) :
    let c := b-1
    let V := nu M c
    let B := (r c:ℝ)
    let q := B/V
    let f := edgesIn c r
    let a := 2*(q*V*d c-f)/d M
    let t := a/2 - (-f/d M)
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let x := fun e => (if e ∈ free H R then a else 0) + (if e ∈ free H T then a else 0)
    let p := fun e => Real.exp (x e) / (1 + Real.exp (x e))
    let m := fun S => (clean c H S).card / pwr (Nat.choose c 2)
    let U := ((W ∩ pairs R).card : ℝ) + (W ∩ pairs T).card
    let l := (R ∩ T).card
    let X := clean c H R
    let Y := clean c H T
    let S := X ∪ Y
    let w := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
    let p' := fun i => if i ∈ S then 1-Real.exp (-w i) else p i
    let D := (S ∩ (P ∪ Q)) ∪ S.filter (fun i => (pairs i ∩ W).card ≤ 1)
    let E := fun i => insert i (pairs i)
    let cov := fun A B => allOn p' (A ∪ B) - allOn p' A*allOn p' B;
    -(∑ i ∈ D, allOn p' (insert i (pairs i \ W))) +
      (∑ i ∈ S, ∑ j ∈ J i, cov (E i) (free H j)) +
      (∑ i ∈ S, ∑ j ∈ G i, cov (E i) (E j)) ≤
      q^2*(V+nu l c) - q*(2*B+(countIn c P T+countIn c Q R)) + 2*q*bigJ c P Q +
      3*eps n/100 - q*(m R+m T) + q*(centerB b H R+centerB b H T) -
      t*U + (t^2-a*t)*(d M+d l) := by
  intro c V B q f a t W x p m U l X Y S w p' D E cov
  have hc := (L80_m46 hn h).1
  have hc' := L80_m86 hn h
  have hN := (L80_m47 hn M u.params.1).2
  have hq' : 0 ≤ q := (L80_m65 hn h hm u).2.1
  have h₀ : a ≤ 0 := (L80_m133 hn h hm u).2.2.2.2.2.2
  have hx (e) : x e ≤ 0 := (L80_m111 (free H R) (free H T) e (δ := -(2*a)) (neg_neg _).le h₀).2
  have hp' : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2 := L80_m154 x hx
  have h₁ : q*(m R+m T) - q^2*(V+nu l c) + q*V*d c/d M*(U + a*(d M+d l)) +
      q*(2*B+(countIn c P T+countIn c Q R))-2*q*bigJ c P Q - 3*eps n/100 ≤
      ∑ i ∈ D, allOn p' (insert i (pairs i \ W)) := L80_m150 hn h hm u hr ht hp hq ha hb
  have ht' : t = q*V*d c/d M := by
    dsimp only [t,a]
    ring
  have h₂ : (∑ i ∈ S, ∑ j ∈ J i, cov (E i) (free H j)) ≤
      q*(centerB b H R+centerB b H T) :=
    L80_m156 b H R T hc' p q hp' hq' S J (fun _ h => h) hj
  have h₃ : (∑ i ∈ S, ∑ j ∈ G i, cov (E i) (E j)) ≤
      (q*V*d c/d M)^2*(d M+d l) :=
    L80_m161 c hc hc' H R T hr ht hN p q hp' hq' G hg ho hi
  rw [← ht'] at h₁ h₃
  linarith only [h₁,h₂,h₃]
theorem L80_m163 (R : Block n) (c : ℕ) (W : Fam n) (hp : ∀ e ∈ W, e.card = 2)
    (Δ : ℝ) (hΔ : ∀ v : Fin n, num W (fun e => v ∈ e) ≤ Δ) :
    let m := fun i => ((pairs i ∩ W).card:ℝ)
    (∑ i ∈ R.powersetCard c, m i*(m i-1)) ≤
    (W.card:ℝ)*(W.card*((R.card-4).choose (c-4):ℝ)+2*Δ*((R.card-3).choose (c-3):ℝ)) := by
  intro m
  have h (i) : m i*(m i-1) =
      ∑ e ∈ W, if e ∈ pairs i then ((pairs i ∩ W.erase e).card:ℝ) else 0 := by
    simpa [m] using L80_m120 i W ∅ (by simp)
  simp_rw [h]
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun e he => L80_m118 R c W hp e (hp e he) Δ hΔ
theorem L80_m164 (hn : cutoff ≤ n) (h : Dense n b y)
    (W : Fam n) (hp : ∀ e ∈ W, e.card = 2) (hw : (W.card:ℝ) ≤ powN n (1001/1000))
    (hΔ : ∀ v : Fin n, num W (fun e => v ∈ e) ≤ powN n (2/1000)) :
    let m := fun i => ((pairs i ∩ W).card:ℝ)
    (∑ i ∈ (Finset.univ : Block n).powersetCard b, m i*(m i-1)) ≤
    (n.choose b:ℝ) * powN n (-1993/1000) := by
  intro m
  have hn' := (L80_m41 hn).1
  have h₀ := L80_m163 (Finset.univ : Block n) b W hp _ hΔ
  rw [Finset.card_univ,Fintype.card_fin] at h₀
  refine h₀.trans ?_
  let A := (n.choose b:ℝ)
  have hpos : 0 ≤ A := Nat.cast_nonneg _
  have hM : 85*n ≤ 100*n := by omega
  have h₃ := L80_m125 hn h hM le_rfl ((L80_m45 hn h).1.trans (Nat.sub_le _ _))
    (z := -2995/1000) (b' := 2/1000) hw (by norm_num) (by norm_num)
  refine (mul_le_mul hw h₃ (by unfold powN; positivity) (by unfold powN; positivity)).trans ?_
  rw [show powN n (1001/1000)*(3*(A*powN n (-2995/1000))) =
    A*(3*(powN n (1001/1000)*powN n (-2995/1000))) by ring]
  apply mul_le_mul_of_nonneg_left _ hpos
  rw [L80_m43 hn']
  exact L80_m50 hn (by norm_num) (by norm_num)
theorem L80_m165 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100) :
    0 ≤ theta n b ∧ theta n b ≤ powN n (-539/1000) := by
  have h₀ := L80_m47 hn n (by omega)
  have h₁ := (L80_m46 hn h).2.1
  have h₂ : d b ≤ 2*(L n)^2 := by
    rw [d, Nat.cast_choose_two]
    linarith only [sq_le_sq' (by linarith only [h₁,Nat.cast_nonneg (α := ℝ) b] : -(2*L n) ≤ (b:ℝ)) h₁, Nat.cast_nonneg (α := ℝ) b]
  have h₃ : 0 ≤ d b := Nat.cast_nonneg _
  have h₄ : 0 ≤ nu n b := by unfold nu; positivity
  have hn' := (L80_m41 hn).1
  refine ⟨div_nonneg (mul_nonneg h₄ h₃) h₀.2.le, ?_⟩
  unfold theta
  rw [div_le_iff₀ h₀.2]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀.1
    (show 0 ≤ powN n (-539/1000) by unfold powN; positivity))
  rw [h.2.1]
  have hv := L80_m44 hn (x := 1+y) (y := -539/1000+2)
    (show 8*(L n)^2 ≤ 10^8*(L n)^2 by linarith only [sq_nonneg (L n)]) (by linarith only [hy])
  rw [← L80_m43 hn' (-539/1000) 2, show powN n 2 = (n:ℝ)^2 from Real.rpow_two _] at hv
  have hp : 0 ≤ powN n (1+y) := by unfold powN; positivity
  linarith only [hv, mul_le_mul_of_nonneg_left h₂ hp]
theorem L80_m166 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (U : Block n) (hu : U ∈ ordinary b H) :
    U.card = b ∧ (b-1) ≤ (free H U).card ∧
    ((free H U).card:ℝ) ≤ powN n (1/1000) ∧
    fair (free H U) ≤ 2*(2:ℝ)^(-d b) ∧ fair (free H U) ≤ powN n (-997/1000) := by
  obtain ⟨ht,hx⟩ := Finset.mem_sdiff.mp hu
  have hb := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
  have hi : (pairs U ∩ inside H).card ≤ 1 := by
    by_contra! hi
    exact hx (Finset.mem_filter.mpr ⟨ht,hi⟩)
  have h₁ := Finset.card_sdiff_add_card_inter (pairs U) (inside H)
  have h₂ : (pairs U).card = b.choose 2 := by rw [pairs,Finset.card_powersetCard,hb]
  have h₃ : b.choose 2 ≤ (free H U).card + 1 := by unfold free; omega
  obtain ⟨hc,hb',hp⟩ := L80_m46 hn h
  have h₄ : b-1 ≤ (free H U).card := by
    have he := Nat.choose_succ_succ (b-1) 1
    rw [Nat.choose_one_right,show (b-1).succ = b by omega] at he
    have ha := Nat.choose_pos hc
    change b.choose 2 = b-1 + (b-1).choose 2 at he
    omega
  refine ⟨hb,h₄,?_,?_,?_⟩
  · have hs : ((free H U).card:ℝ) ≤ d b := by
      unfold d
      exact Nat.cast_le.mpr (by unfold free; omega)
    refine hs.trans ?_
    have hz := (L80_m41 hn).2.2
    rw [d,Nat.cast_choose_two]
    have hb₀ := Nat.cast_nonneg (α := ℝ) b
    have hl := (L80_m41 hn).2.1
    linarith only [hb₀,hz,sq_nonneg (L n),
      mul_le_mul hb' hb' hb₀ (by linarith only [hl])]
  · have h₅ : (b.choose 2:ℝ) ≤ ((free H U).card:ℝ)+1 := by exact_mod_cast h₃
    calc
      _ = (2:ℝ)^(-((free H U).card:ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast, fair, pwr, one_div]
      _ ≤ (2:ℝ)^((1:ℝ)+ -d b) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by unfold d; linarith only [h₅])
      _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  · have h₅ : pwr (b-1) ≤ pwr (free H U).card := pow_le_pow_right₀ (by norm_num) h₄
    rw [fair,div_le_iff₀ (by unfold pwr; positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.trans h₅)
      (show 0 ≤ powN n (-997/1000) by unfold powN; positivity))
    rw [L80_m43 (L80_m41 hn).1]
    exact (show 1 ≤ powN n 0 from (Real.rpow_zero _).ge).trans (L80_m49 hn (by norm_num))
theorem L80_m167 (hn : cutoff ≤ n) (x : Block n → ℝ)
    (hx : ∀ i, -powN n (-998/1000) ≤ x i ∧ x i ≤ 0)
    (S : Fam n) (hS : (S.card:ℝ) ≤ powN n (1/1000)) :
    let p := fun e => Real.exp (x e)/(1+Real.exp (x e))
    (1-powN n (-997/1000))*fair S ≤ allOn p S := by
  intro p
  let δ := powN n (-998/1000)
  have hd : δ ≤ 1 := (L80_m49 hn (show (-998:ℝ)/1000 ≤ 0 by norm_num)).trans
    (Real.rpow_zero _).le
  have hδ : 0 ≤ δ := by dsimp only [δ]; unfold powN; positivity
  have h₁ : 1-pwr S.card*allOn p S ≤ (-(∑ e ∈ S, x e)+S.card*δ^2)/2 :=
    (L80_m91 x δ hx hd S).2.2
  have h₂ : (S.card:ℝ)*δ ≤ powN n (-997/1000) := by
    refine (mul_le_mul_of_nonneg_right hS hδ).trans ?_
    dsimp only [δ]
    rw [L80_m43 (L80_m41 hn).1]
    exact L80_m49 hn (by norm_num)
  have h₃ : (S.card:ℝ)*δ^2 ≤ (S.card:ℝ)*δ := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hd hδ]
  have h₄ : (S.card:ℝ)*(-δ) ≤ ∑ e ∈ S, x e := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun e _ => (hx e).1
  rw [fair,← mul_div_assoc,mul_one,div_le_iff₀ (by unfold pwr; positivity)]
  linarith only [h₁,h₂,h₃,h₄]
theorem L80_m168 (b : ℕ) (H W : Fam n) (hd : Disjoint W (inside H)) :
    (∑ e ∈ W, localTheta b H e) =
    ∑ U ∈ ordinary b H, ((pairs U ∩ W).card:ℝ)*fair (free H U) := by
  unfold localTheta
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro U _
  have h : W ∩ free H U = pairs U ∩ W := by
    ext e
    simp only [Finset.mem_inter,free,Finset.mem_sdiff]
    exact ⟨fun he => ⟨he.2.1,he.1⟩,fun he =>
      ⟨he.2,he.1,Finset.disjoint_left.mp hd he.2⟩⟩
  rw [Finset.sum_ite_mem,h,Finset.sum_const,nsmul_eq_mul]
theorem L80_m169 (S W : Fam n) (h : (S ∩ W).card = 1) :
    fair (S \ W) = 2*fair S := by
  have ht := Finset.card_sdiff_add_card_inter S W
  rw [h] at ht
  unfold fair pwr
  rw [← ht,pow_succ]
  field_simp
theorem L80_m170 (m : ℕ) (p p' v a r : ℝ) (hp : 0 ≤ p) (hp' : p ≤ v) (hv : v ≤ r)
    (ha : v ≤ 2*a) (ht : m = 1 → (1-r)*(2*v) ≤ p') :
    (if 1 ≤ m then p+2*p^2 else 0) - (if m = 1 then p' else 0) ≤
      (-1+4*r)*((m:ℝ)*v) + 4*a*((m:ℝ)*((m:ℝ)-1)) := by
  have h₀ := hp.trans hp'
  have hr := h₀.trans hv
  have h₁ := mul_le_mul (hp'.trans hv) hp' hp hr
  by_cases hm : 1 ≤ m
  · rw [if_pos hm]
    by_cases he : m = 1
    · rw [if_pos he,he,Nat.cast_one]
      linarith only [h₁,hp',ht he]
    rw [if_neg he]
    have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ (m:ℝ) by linarith only [h₂]) h₀
    have h₄ := mul_le_mul_of_nonneg_left h₃ hr
    have h₅ := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)
    have h₆ := mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (show 0 ≤ a by linarith only [h₀,ha]) (Nat.cast_nonneg (α := ℝ) m))
    linarith only [h₁,hp',h₃,h₄,h₅,h₆,mul_nonneg hr h₀]
  · have he : m = 0 := by omega
    simp [he]
theorem L80_m171 (hn : cutoff ≤ n) (h : Dense n b y)
    (H W : Fam n) (hd : Disjoint W (inside H)) (x : Block n → ℝ)
    (hx : ∀ i, -powN n (-998/1000) ≤ x i ∧ x i ≤ 0) :
    let p := fun e => Real.exp (x e)/(1+Real.exp (x e))
    let O := ordinary b H
    let m := fun U => (pairs U ∩ W).card
    let A := ∑ e ∈ W, localTheta b H e
    let a := (2:ℝ)^(-d b)
    let g := fun U => allOn p (free H U)
    (∑ U ∈ O with 1 ≤ m U, (g U+2*(g U)^2)) -
      (∑ U ∈ O with m U = 1, allOn p (free H U \ W)) ≤
      (-1+4*powN n (-997/1000))*A +
      4*a*(∑ U ∈ (Finset.univ : Block n).powersetCard b, (m U:ℝ)*((m U:ℝ)-1)) := by
  intro p O m A a g
  have hs : O ⊆ (Finset.univ : Block n).powersetCard b := fun _ hu =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
  have h₀ (U : Block n) : 0 ≤ (m U:ℝ)*((m U:ℝ)-1) := by
    by_cases hz : m U = 0
    · simp [hz]
    have h₁ : 1 ≤ (m U:ℝ) := by exact_mod_cast (show 1 ≤ m U by omega)
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h₁)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun U _ _ => h₀ U))
    (show 0 ≤ 4*a by dsimp only [a]; positivity)))
  dsimp only [A]
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,L80_m168 b H W hd,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro U hu
  obtain ⟨_,_,hs',hf,hf'⟩ := L80_m166 hn h H U hu
  have ht := L80_m151 p (L80_m154 x (fun e => (hx e).2)) (free H U)
  apply L80_m170 (m U) _ _ _ a _ ht.1 ht.2.1 hf' hf
  intro hm
  have he : free H U ∩ W = pairs U ∩ W := by
    ext e
    simp only [Finset.mem_inter,free,Finset.mem_sdiff]
    exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' =>
      ⟨⟨h'.1,Finset.disjoint_left.mp hd h'.2⟩,h'.2⟩⟩
  have he' : (free H U ∩ W).card = 1 := by rw [he]; exact hm
  rw [← L80_m169 _ _ he']
  exact L80_m167 hn x hx _ ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hs')
theorem L80_m172 (hn : cutoff ≤ n) (h : Dense n b y) (H W : Fam n)
    (hs : W ⊆ free H Finset.univ) :
    let A := ∑ e ∈ W, localTheta b H e
    A ≤ W.card*(2*theta n b) ∧
    (∑ e ∈ W, penalty b H e) ≤ A + W.card*((theta n b)^2/2) := by
  intro A
  have ht := (L80_m60 hn h).1
  have hc := (L80_m46 hn h).1
  have h₁ : 1 ≤ d b := by
    have hh := Nat.choose_pos (show 2 ≤ b by omega)
    unfold d
    exact_mod_cast (show 1 ≤ b.choose 2 from hh)
  constructor
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun e he => L80_m59 hn h H e (hs he)
  · dsimp only [A]
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro e _
    have h₂ : 0 ≤ localTheta b H e := by
      unfold localTheta
      exact Finset.sum_nonneg fun _ _ => by unfold fair pwr; positivity
    unfold penalty
    linarith only [mul_nonneg h₂ (mul_nonneg (sub_nonneg.mpr h₁) ht)]
theorem L80_m173 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (W : Fam n) (hw : (W.card:ℝ) ≤ powN n (1001/1000))
    (A J : ℝ) (hA : A ≤ W.card*(2*theta n b))
    (hJ : J ≤ (n.choose b:ℝ)*powN n (-1993/1000)) :
    4*powN n (-997/1000)*A + W.card*((theta n b)^2/2) +
      4*(2:ℝ)^(-d b)*J ≤ eps n/100 := by
  have hn' := (L80_m41 hn).1
  obtain ⟨ht,ht'⟩ := L80_m165 hn h hy
  have h₁ : powN n (-997/1000)*((W.card:ℝ)*theta n b) ≤ powN n (-2/1000) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hw ht' ht (by unfold powN; positivity))
      (show 0 ≤ powN n (-997/1000) by unfold powN; positivity)).trans ?_
    rw [L80_m43 hn',L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₂ : W.card*(theta n b)^2 ≤ powN n (-2/1000) := by
    refine (mul_le_mul hw (pow_le_pow_left₀ ht ht' 2) (sq_nonneg _)
      (by unfold powN; positivity)).trans ?_
    rw [sq,L80_m43 hn',L80_m43 hn']
    exact L80_m49 hn (by norm_num)
  have h₃ : (2:ℝ)^(-d b)*J ≤ powN n (-2/1000) := by
    refine (mul_le_mul_of_nonneg_left hJ (show 0 ≤ (2:ℝ)^(-d b) by positivity)).trans ?_
    rw [← mul_assoc,mul_comm _ (n.choose b:ℝ)]
    change nu n b * _ ≤ _
    rw [h.2.1,L80_m43 hn']
    exact L80_m49 hn (by linarith only [hy])
  have h₄ := (L80_m50 hn (a := 130) (x := -2/1000) (y := -1/1000)
    (by norm_num) (by norm_num)).trans (L80_m56 hn le_rfl)
  have h₅ := mul_le_mul_of_nonneg_left hA (show 0 ≤ powN n (-997/1000) by unfold powN; positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅,show 0 ≤ powN n (-2/1000) by unfold powN; positivity]
theorem L80_m174 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (u : Batch n b k y H M K r) {R T : Block n} {P Q : Fam n}
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (x : Block n → ℝ) (hx : ∀ i, -powN n (-998/1000) ≤ x i ∧ x i ≤ 0) :
    let p := fun e => Real.exp (x e)/(1+Real.exp (x e))
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let O := ordinary b H
    let m := fun U => (pairs U ∩ W).card
    let g := fun U => allOn p (free H U)
    (∑ U ∈ O with 1 ≤ m U, (g U+2*(g U)^2)) -
      (∑ U ∈ O with m U = 1, allOn p (free H U \ W)) ≤
      -(∑ e ∈ W, penalty b H e)+eps n/100 := by
  intro p W O m g
  obtain ⟨hd,hpair,hw,_⟩ := L80_m130 hn h u hp hq
  have hpair' (e) (he : e ∈ W) : e.card = 2 := hpair e (Finset.mem_union.mpr (.inl he))
  have hs : W ⊆ free H Finset.univ := fun e he => Finset.mem_sdiff.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hpair' e he⟩,Finset.disjoint_left.mp hd he⟩
  have ht : W ⊆ inside P ∪ inside Q := by
    intro e he
    rcases Finset.mem_union.mp he with hf | hf
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mp hf).1)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mp hf).1)
  have hΔ (v : Fin n) : num W (fun e => v ∈ e) ≤ powN n (2/1000) := by
    have h₀ := (L80_m127 ht v).trans (add_le_add (L80_m128 hp v) (L80_m128 hq v))
    have h₁ := (L80_m122 hn h).2
    have h₂ := L80_m50 hn (x := 1/1000) (y := 2/1000) (a := 2) (by norm_num) (by norm_num)
    linarith only [h₀,h₁,h₂]
  have hj := L80_m164 hn h W hpair' hw hΔ
  have ha := L80_m172 hn h H W hs
  have he := L80_m173 hn h hy W hw _ _ ha.1 hj
  refine (L80_m171 hn h H W hd x hx).trans ?_
  linarith only [ha.2,he]
theorem L80_m175 {U : Block n} {v : Fin n} (hv : v ∉ U) :
    (star U v).card = U.card := by
  have h : pairs U ⊆ pairs (insert v U) :=
    Finset.powersetCard_mono (fun _ h' => Finset.mem_insert.mpr (.inr h'))
  rw [star,Finset.card_sdiff_of_subset h,pairs,pairs,Finset.card_powersetCard,
    Finset.card_powersetCard,Finset.card_insert_of_notMem hv]
  have he := Nat.choose_succ_succ U.card 1
  rw [Nat.choose_one_right] at he
  change (U.card+1).choose 2 = U.card + U.card.choose 2 at he
  omega
theorem L80_m176 {U : Block n} {v : Fin n} {e : Block n} (he : e ∈ star U v) :
    v ∈ e ∧ ∃ u ∈ U, u ∈ e := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hi
  constructor
  · by_contra hv
    apply hn
    refine Finset.mem_powersetCard.mpr ⟨?_,hc⟩
    intro u hu
    rcases Finset.mem_insert.mp (hs hu) with h | h
    · exact False.elim (hv (h ▸ hu))
    · exact h
  · by_contra! h
    have hl : e ⊆ {v} := by
      intro u hu
      rcases Finset.mem_insert.mp (hs hu) with h' | h'
      · exact Finset.mem_singleton.mpr h'
      · exact False.elim (h u h' hu)
    have hh := Finset.card_le_card hl
    rw [Finset.card_singleton,hc] at hh
    omega
theorem L80_m177 (U : Block n) (B : Fam n) (hp : ∀ e ∈ B, e.card = 2)
    (Δ : ℝ) (hΔ : ∀ v : Fin n, num B (fun e => v ∈ e) ≤ Δ) :
    let V := (Finset.univ : Block n).filter fun v => v ∉ U ∧ Disjoint (star U v) B
    (n:ℝ) ≤ V.card + U.card + 2*U.card*Δ := by
  intro V
  let S := fun u : Fin n => B.filter fun e => u ∈ e
  let T := U.biUnion S
  let A := T.biUnion (fun e => e)
  have h₁ : (T.card:ℝ) ≤ U.card*Δ := by
    have h₀ := (Nat.cast_le (α := ℝ)).mpr (show T.card ≤ ∑ u ∈ U, (S u).card from
      Finset.card_biUnion_le)
    rw [Nat.cast_sum] at h₀
    refine h₀.trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro u _
    have h := hΔ u
    rw [L80_m116,Finset.sum_boole] at h
    exact h
  have h₂ : (A.card:ℝ) ≤ (T.card:ℝ)*2 := by
    have h₀ := (Nat.cast_le (α := ℝ)).mpr
      (show A.card ≤ ∑ e ∈ T, e.card from Finset.card_biUnion_le)
    rw [Nat.cast_sum] at h₀
    refine h₀.trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro e he
    obtain ⟨_,_,hf⟩ := Finset.mem_biUnion.mp he
    rw [hp e (Finset.mem_filter.mp hf).1]
    norm_num
  have hs : (Finset.univ : Block n) ⊆ V ∪ U ∪ A := by
    intro v hv
    by_cases hu : v ∈ U
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hu)))
    by_cases hd : Disjoint (star U v) B
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inl (Finset.mem_filter.mpr ⟨hv,hu,hd⟩))))
    obtain ⟨e,he,heb⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨hve,u,hum,hue⟩ := L80_m176 he
    have ht : e ∈ T := Finset.mem_biUnion.mpr ⟨u,hum,Finset.mem_filter.mpr ⟨heb,hue⟩⟩
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨e,ht,hve⟩))
  have h₃ : n ≤ V.card + U.card + A.card := by
    have hl := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ,Fintype.card_fin] at hl
    have ht := Finset.card_union_le V U
    omega
  have h₄ : (n:ℝ) ≤ (V.card:ℝ)+U.card+A.card := by exact_mod_cast h₃
  linarith only [h₁,h₂,h₄]
theorem L80_m178 (c : ℕ) (P Q : Fam n) :
    bigJ c P Q = bigJ c Q P := by
  have h (A B : Fam n) : bigJ c A B ≤ bigJ c B A := by
    let D := fun S T : Fam n =>
      @Finset.filter _ (fun uv : Block n × Block n => 3*c < 4*(uv.1 ∩ uv.2).card)
        (fun _ => Classical.propDecidable _) (S ×ˢ T)
    have hmem (S T) (uv : Block n × Block n) : uv ∈ D S T ↔
        (uv.1 ∈ S ∧ uv.2 ∈ T) ∧ 3*c < 4*(uv.1 ∩ uv.2).card := by
      simp only [D,Finset.mem_filter,Finset.mem_product]
    unfold bigJ num
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun uv => (uv.2,uv.1))
    · intro uv huv
      obtain ⟨⟨hu,hv⟩,hx⟩ := (hmem A B uv).mp huv
      refine (hmem B A (uv.2,uv.1)).mpr ⟨⟨hv,hu⟩,?_⟩
      rw [Finset.inter_comm]
      exact hx
    · intro u _ v _ h'
      exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  exact le_antisymm (h P Q) (h Q P)
theorem L80_m179 (c : ℕ) (P Q X : Fam n) :
    let A := (X ∩ P).filter fun U => ∀ V ∈ Q, 4*(U ∩ V).card ≤ 3*c
    ((X ∩ P).card:ℝ) ≤ A.card + bigJ c P Q := by
  intro A
  let D := @Finset.filter _ (fun uv : Block n × Block n => 3*c < 4*(uv.1 ∩ uv.2).card)
    (fun _ => Classical.propDecidable _) (P ×ˢ Q)
  have hmem (uv : Block n × Block n) : uv ∈ D ↔
      (uv.1 ∈ P ∧ uv.2 ∈ Q) ∧ 3*c < 4*(uv.1 ∩ uv.2).card := by
    simp only [D,Finset.mem_filter,Finset.mem_product]
  have h₀ : ∀ U ∈ (X ∩ P) \ A, ∃ V ∈ Q, 3*c < 4*(U ∩ V).card := by
    intro U hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hu
    by_contra! h
    exact h₂ (Finset.mem_filter.mpr ⟨h₁,h⟩)
  choose! f hf hg using h₀
  have h₁ : ((X ∩ P) \ A).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun U => (U,f U))
    · intro U hu
      exact (hmem (U,f U)).mpr
        ⟨⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2,hf U hu⟩,hg U hu⟩
    · intro U _ V _ h
      exact congrArg Prod.fst h
  have h₂ := Finset.card_sdiff_add_card_inter (X ∩ P) A
  rw [Finset.inter_eq_right.mpr (show A ⊆ X ∩ P from Finset.filter_subset _ _)] at h₂
  change ((X ∩ P).card:ℝ) ≤ A.card + (D.card:ℝ)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)
theorem L80_m180 (hn : cutoff ≤ n) (h : Dense n b y) :
    ((b-1:ℕ):ℝ) ≤ powN n (1/1000) := by
  have hb := (L80_m46 hn h).2.1
  have h₀ := (L80_m41 hn).2
  have h₁ : ((b-1:ℕ):ℝ) ≤ (b:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  linarith only [hb,h₀.1,h₀.2,h₁,sq_nonneg (L n-1)]
theorem L80_m181 (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hu : U.card = b-1) (B : Fam n) (hp : ∀ e ∈ B, e.card = 2)
    (hΔ : ∀ v : Fin n, num B (fun e => v ∈ e) ≤ powN n (520/1000)) :
    let V := (Finset.univ : Block n).filter fun v => v ∉ U ∧ Disjoint (star U v) B
    (n:ℝ)-powN n (53/100) ≤ V.card*(1-powN n (-997/1000)) := by
  intro V
  have h₁ : (n:ℝ) ≤ V.card+U.card+2*U.card*powN n (520/1000) :=
    L80_m177 U B hp _ hΔ
  have h₂ : (U.card:ℝ) ≤ powN n (1/1000) := by rw [hu]; exact L80_m180 hn h
  have h₃ := h₂.trans (L80_m49 hn (show (1:ℝ)/1000 ≤ 521/1000 by norm_num))
  have h₄ : (U.card:ℝ)*powN n (520/1000) ≤ powN n (521/1000) := by
    refine (mul_le_mul_of_nonneg_right h₂ (by unfold powN; positivity)).trans ?_
    rw [L80_m43 (L80_m41 hn).1]
    exact L80_m49 hn (by norm_num)
  have h₅ : (V.card:ℝ) ≤ powN n 1 := by
    have h₀ := Finset.card_le_card (Finset.subset_univ V)
    rw [Finset.card_univ,Fintype.card_fin] at h₀
    rw [powN,Real.rpow_one]
    exact Nat.cast_le.mpr h₀
  have h₆ : (V.card:ℝ)*powN n (-997/1000) ≤ powN n (521/1000) := by
    refine (mul_le_mul_of_nonneg_right h₅ (by unfold powN; positivity)).trans ?_
    rw [L80_m43 (L80_m41 hn).1]
    exact L80_m49 hn (by norm_num)
  have h₇ := L80_m50 hn (a := 4) (x := 521/1000) (y := 53/100)
    (by norm_num) (by norm_num)
  linarith only [h₁,h₃,h₄,h₆,h₇]
theorem L80_m182 (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hu : U.card = b-1) (B : Fam n) (hp : ∀ e ∈ B, e.card = 2)
    (hΔ : ∀ v : Fin n, num B (fun e => v ∈ e) ≤ powN n (520/1000))
    (x : Block n → ℝ) (hx : ∀ i, -powN n (-998/1000) ≤ x i ∧ x i ≤ 0) :
    let p := fun e => Real.exp (x e)/(1+Real.exp (x e))
    let V := (Finset.univ : Block n).filter fun v => v ∉ U ∧ Disjoint (star U v) B
    ((n:ℝ)-powN n (53/100))/pwr (b-1) ≤ ∑ v ∈ V, allOn p (star U v) := by
  intro p V
  have h₀ := L80_m181 hn h U hu B hp hΔ
  refine (div_le_div_of_nonneg_right h₀ (by unfold pwr; positivity)).trans ?_
  change (V.card:ℝ)*(1-powN n (-997/1000))/pwr (b-1) ≤ _
  rw [mul_div_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro v hv
  have hv' := (Finset.mem_filter.mp hv).2.1
  have he := (L80_m175 hv').trans hu
  refine le_trans ?_ (L80_m167 hn x hx (star U v) (by rw [he]; exact L80_m180 hn h))
  rw [fair,he,← mul_div_assoc,mul_one]
theorem L80_m183 (hn : cutoff ≤ n) (h : Dense n b y) :
    (n:ℝ)/pwr (b-1) ≤ powN n (-9/10)/2 ∧
    (2*(n:ℝ)*powN n (55/100))/pwr (b-1) ≤ eps n/100 := by
  have hn' := (L80_m41 hn).1
  have h₀ := (L80_m46 hn h).2.2
  have hp : 0 < powN n (1998/1000) := Real.rpow_pos_of_pos (by linarith only [hn']) _
  have he := show powN n 1 = n from Real.rpow_one _
  constructor
  · rw [div_le_iff₀ (hp.trans_le h₀)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by unfold powN; positivity))
    have h₁ := L80_m50 hn (a := 2) (x := 1) (y := -9/10+1998/1000)
      (by norm_num) (by norm_num)
    rw [he,← L80_m43 hn'] at h₁
    linarith only [h₁]
  · refine le_trans (b := 2*powN n (-2/1000)) ?_ ?_
    · rw [div_le_iff₀ (hp.trans_le h₀)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by unfold powN; positivity))
      have h₁ := L80_m49 hn (show (1:ℝ)+55/100 ≤ -2/1000+1998/1000 by norm_num)
      rw [← L80_m43 hn',← L80_m43 hn',he] at h₁
      linarith only [h₁]
    · have h₁ := (L80_m50 hn (a := 20) (x := -2/1000) (y := -1/1000)
        (by norm_num) (by norm_num)).trans (L80_m56 hn le_rfl)
      linarith only [h₁]
theorem L80_m184 (hn : cutoff ≤ n) (h : Dense n b y)
    {B J A : ℝ} (hB : B ≤ (n:ℝ)) (hJ : 0 ≤ J) (ha : B ≤ A + J + powN n (55/100)) :
    B*n/pwr (b-1) - J*(powN n (-9/10)/2) - eps n/100 ≤
      A*(((n:ℝ)-powN n (53/100))/pwr (b-1)) := by
  obtain ⟨h₁,h₂⟩ := L80_m183 hn h
  have h₃ := L80_m49 hn (show (53:ℝ)/100 ≤ 55/100 by norm_num)
  have h₄ : powN n (53/100) ≤ (n:ℝ) :=
    (L80_m49 hn (show (53:ℝ)/100 ≤ 1 by norm_num)).trans (Real.rpow_one _).le
  have hp : 0 ≤ powN n (53/100) := by unfold powN; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₁ hJ
  have h₆ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₄)
  have h₇ := mul_le_mul_of_nonneg_right hB hp
  have h₈ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n)
  have h₉ : B*n - J*n - 2*n*powN n (55/100) ≤ A*((n:ℝ)-powN n (53/100)) := by
    linarith only [h₆,h₇,h₈,mul_nonneg hJ hp,
      mul_nonneg hp (show 0 ≤ powN n (55/100) by unfold powN; positivity)]
  have h₁₀ := div_le_div_of_nonneg_right h₉ (show 0 ≤ pwr (b-1) by unfold pwr; positivity)
  rw [sub_div,sub_div] at h₁₀
  rw [← mul_div_assoc] at h₅
  rw [← mul_div_assoc A]
  linarith only [h₁₀,h₅,h₂]
theorem L80_m185 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {R : Block n} {P : Fam n}
    (hp : P ∈ shapes R K (b-1) r) (ha : admB b H P) (Q B : Fam n)
    (hb : ∀ e ∈ B, e.card = 2)
    (hΔ : ∀ v : Fin n, num B (fun e => v ∈ e) ≤ powN n (520/1000))
    (x : Block n → ℝ) (hx : ∀ i, -powN n (-998/1000) ≤ x i ∧ x i ≤ 0) :
    let c := b-1
    let p := fun e => Real.exp (x e)/(1+Real.exp (x e))
    let A := (clean c H R ∩ P).filter fun U => ∀ V ∈ Q, 4*(U ∩ V).card ≤ 3*c
    let V := fun U => (Finset.univ : Block n).filter fun v => v ∉ U ∧ Disjoint (star U v) B
    (r c:ℝ)*n/pwr c - bigJ c P Q * (powN n (-9/10)/2) - eps n/100 ≤
      ∑ U ∈ A, ∑ v ∈ V U, allOn p (star U v) := by
  intro c p A V
  have hc := (L80_m46 hn h).1
  have h₁ := L80_m138 c H P R (L80_m17 hp).1
  rw [(L80_m141 c hc hp R).1] at h₁
  have h₂ : ((clean c H R ∩ P).card:ℝ) ≤ A.card + bigJ c P Q :=
    L80_m179 c P Q (clean c H R)
  have h₃ : (r c:ℝ) ≤ A.card + bigJ c P Q + powN n (55/100) :=
    h₁.trans (add_le_add h₂ ha.2.1)
  refine (L80_m184 hn h (L80_m48 hn h u).1 (show 0 ≤ bigJ c P Q from Nat.cast_nonneg _)
    h₃).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro U hu
  have hU : U ∈ clean c H R := (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1
  have hu' : U.card = c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
  exact L80_m182 hn h U hu' B hb hΔ x hx
theorem L80_m186 (c : ℕ) (hc₀ : 2 ≤ c) (H P Q : Fam n) (R : Block n)
    (U : Block n) (hu : U ∈ clean c H R ∩ P)
    (v : Fin n) (hv : v ∉ U)
    (hd : Disjoint (star U v) (((inside P \ inside H) ∪ (inside Q \ inside H)) ∪ inside H)) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    (U,v) ∈ stars c H P ∧ insert v U ∈ tests (c+1) H ∧
      ∀ Z : Fam n, (∀ V ∈ tests (c+1) H, ¬free H V ⊆ Z ∪ W) → ¬star U v ⊆ Z := by
  intro W
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h₁
  have hc := (Finset.mem_powersetCard.mp h₃).2
  have hF : Disjoint (pairs (insert v U)) (inside H) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    by_cases h : e ∈ pairs U
    · exact Finset.disjoint_left.mp h₄ h hf
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨he,h⟩) (Finset.mem_union.mpr (.inr hf))
  have hS : (U,v) ∈ stars c H P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,Finset.mem_univ _⟩,hc,hv,hF⟩
  have ht : insert v U ∈ tests (c+1) H := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,by rw [Finset.card_insert_of_notMem hv,hc]⟩,?_⟩
    intro hi
    by_cases h : 2 ≤ (insert v U).card
    · obtain ⟨e,he⟩ := Finset.powersetCard_nonempty.mpr h
      exact Finset.disjoint_left.mp hF he (Finset.mem_biUnion.mpr ⟨_,hi,he⟩)
    · have h' := Finset.card_insert_of_notMem hv
      omega
  refine ⟨hS,ht,?_⟩
  intro Z hz hs
  apply hz _ ht
  intro e he
  obtain ⟨he',hne⟩ := Finset.mem_sdiff.mp he
  by_cases h : e ∈ pairs U
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨U,h₂,h⟩,hne⟩))))
  · exact Finset.mem_union.mpr (.inl (hs (Finset.mem_sdiff.mpr ⟨he',h⟩)))
theorem L80_m187 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (hm : margin y) (u : Batch n b k y H M K r) {R T : Block n} {P Q : Fam n}
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (ha : admB b H P) (hb : admB b H Q) :
    let c := b-1
    let V := nu M c
    let B := (r c : ℝ)
    let q := B/V
    let f := edgesIn c r
    let a := 2*(q*V*d c-f)/d M
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let x := fun e => (if e ∈ free H R then a else 0) + (if e ∈ free H T then a else 0)
    let p := fun e => Real.exp (x e) / (1 + Real.exp (x e))
    let O := ordinary b H
    let m := fun U => (pairs U ∩ W).card
    let g := fun U => allOn p (free H U)
    let A := fun (R : Block n) (P Q : Fam n) => (clean c H R ∩ P).filter fun U => ∀ V ∈ Q, 4*(U ∩ V).card ≤ 3*c
    let Z := fun U => (Finset.univ : Block n).filter fun v =>
      v ∉ U ∧ Disjoint (star U v) (W ∪ inside H)
    let st := fun R P Q => ∑ U ∈ A R P Q, ∑ v ∈ Z U, allOn p (star U v)
    (∑ U ∈ O with 1 ≤ m U, (g U+2*(g U)^2)) -
      (∑ U ∈ O with m U = 1, allOn p (free H U \ W)) -
      st R P Q - st T Q P + eps n/20 ≤
      -(∑ e ∈ W, penalty b H e) - 2*(B*n/pwr c) +
      bigJ c P Q * powN n (-9/10) + 8*eps n/100 := by
  intro c V B q f a W x p O m g A Z st
  obtain ⟨_,hpair,_,hΔ,_⟩ := L80_m130 hn h u hp hq
  obtain ⟨_,_,_,hδ,_,hlo,hhi⟩ := L80_m133 hn h hm u
  have h₀ : -powN n (-998/1000) ≤ 2*a := hlo
  have h₀' : a ≤ 0 := hhi
  have hx (e) : -powN n (-998/1000) ≤ x e ∧ x e ≤ 0 := L80_m111 (free H R) (free H T) e h₀ h₀'
  have h₁ : (∑ U ∈ O with 1 ≤ m U, (g U+2*(g U)^2)) -
      (∑ U ∈ O with m U = 1, allOn p (free H U \ W)) ≤
      -(∑ e ∈ W, penalty b H e)+eps n/100 := L80_m174 hn h hy u hp hq x hx
  have h₂ : B*n/pwr c - bigJ c P Q * (powN n (-9/10)/2) - eps n/100 ≤ st R P Q :=
    L80_m185 hn h u hp ha Q (W ∪ inside H) hpair hΔ x hx
  have h₃ : B*n/pwr c - bigJ c Q P * (powN n (-9/10)/2) - eps n/100 ≤ st T Q P :=
    L80_m185 hn h u hq hb P (W ∪ inside H) hpair hΔ x hx
  rw [L80_m178 c Q P] at h₃
  linarith only [h₁,h₂,h₃]
theorem L80_m188 (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (R T : Block n) (p t : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2)
    (U : Block n) (hu : U ∈ ordinary b H) :
    let S := clean (b-1) H R ∪ clean (b-1) H T
    let p' := fun i => if i ∈ S then 1-Real.exp (-t i) else p i
    allOn p' (free H U) ≤ 1/2 := by
  intro S p'
  have h₀ := (L80_m147 (b-1) (L80_m86 hn h) H R T p t).1 (free H U)
    (fun _ he => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2)
  have h₁ := (L80_m151 p hp (free H U)).2.1
  have h₂ := (L80_m166 hn h H U hu).2.2.2.2
  have h₃ := L80_m50 hn (a := 2) (x := -997/1000) (y := 0) (by norm_num) (by norm_num)
  rw [powN, powN, Real.rpow_zero] at h₃
  refine h₀.le.trans (h₁.trans (h₂.trans ?_))
  unfold powN
  linarith only [h₃]
theorem L80_m189 (hn : cutoff ≤ n) (h : Dense n b y)
    (H P Q : Fam n) (R : Block n) (U : Block n)
    (hu : U ∈ clean (b-1) H R ∩ P) (v : Fin n) (hv : v ∉ U)
    (hd : Disjoint (star U v) (((inside P \ inside H) ∪ (inside Q \ inside H)) ∪ inside H)) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    (star U v).Nonempty ∧
      ∀ Z : Fam n, (∀ V ∈ tests b H, ¬free H V ⊆ Z ∪ W) → ¬star U v ⊆ Z := by
  intro W
  have hc := (L80_m46 hn h).1
  refine ⟨Finset.card_pos.mp ?_,?_⟩
  · rw [L80_m175 hv]
    have h₀ := (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1).2
    omega
  · have hh := (L80_m186 (b-1) hc H P Q R U hu v hv hd).2.2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hh
    exact hh
theorem L80_m190 (hn : cutoff ≤ n) (h : Dense n b y)
    (H P Q : Fam n) (R T : Block n) (U : Block n)
    (hu : U ∈ (clean (b-1) H R ∩ P) ∪ (clean (b-1) H T ∩ Q)) (v : Fin n) (hv : v ∉ U)
    (hd : Disjoint (star U v) (((inside P \ inside H) ∪ (inside Q \ inside H)) ∪ inside H)) :
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    (star U v).Nonempty ∧
      ∀ Z : Fam n, (∀ V ∈ tests b H, ¬free H V ⊆ Z ∪ W) → ¬star U v ⊆ Z := by
  intro W
  rcases Finset.mem_union.mp hu with h₁ | h₁
  · exact L80_m189 hn h H P Q R U h₁ v hv hd
  · rw [Finset.union_comm (inside P \ inside H)] at hd
    dsimp only [W]
    rw [Finset.union_comm (inside P \ inside H)]
    exact L80_m189 hn h H Q P T U h₁ v hv hd
theorem L80_m191 {c : ℕ} (hc : 2 ≤ c) {R : Block n} {P : Fam n}
    (hp : P ∈ shapes R K c r) (A : Fam n) (ha : ∀ U ∈ A, U ∈ P ∧ U.card = c) :
    A.card ≤ r c := by
  simp only [shapes,Finset.mem_filter] at hp
  have h := hp.2 c (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  rw [← h]
  refine Finset.card_le_card ?_
  exact fun U hu => Finset.mem_filter.mpr (ha U hu)
theorem L80_m192 (c : ℕ) (U : Block n) (hu : U.card = c) (W : Fam n)
    (hm : (pairs U ∩ W).card ≤ 1) :
    fair (pairs U \ W) ≤ 2*(2:ℝ)^(-d c) := by
  have h₀ := Finset.card_sdiff_add_card_inter (pairs U) W
  have h₁ : (pairs U).card = c.choose 2 := by rw [pairs,Finset.card_powersetCard,hu]
  have h₂ : (c.choose 2:ℝ) ≤ ((pairs U \ W).card:ℝ)+1 := by
    exact_mod_cast (show c.choose 2 ≤ (pairs U \ W).card + 1 by omega)
  calc
    _ = (2:ℝ)^(-((pairs U \ W).card:ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast, fair, pwr, one_div]
    _ ≤ (2:ℝ)^((1:ℝ)+ -d c) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by unfold d; linarith only [h₂])
    _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
theorem L80_m193 (hn : cutoff ≤ n) {c : ℕ} (hc : c ≠ 2)
    (R T : Block n) (hr : R.card = M) (ht : T.card = M) (I W : Fam n)
    (hI : I ⊆ R.powersetCard c ∪ T.powersetCard c)
    (hw : ∀ i ∈ I, (pairs i ∩ W).card ≤ 1)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (q : ℝ) (hq : 0 ≤ q) (hv : q*nu M c ≤ n) (hm : ∀ i ∈ I, p i ≤ 2*q) :
    (∑ i ∈ I, allOn p (insert i (pairs i \ W))) ≤ powN n (101/100) := by
  let a := (2:ℝ)^(-d c)
  have h₁ := (Finset.card_le_card hI).trans (Finset.card_union_le _ _)
  rw [Finset.card_powersetCard,Finset.card_powersetCard,hr,ht,← two_mul] at h₁
  have h₂ : (I.card:ℝ) ≤ 2*(M.choose c:ℝ) := by exact_mod_cast h₁
  refine le_trans (b := (I.card:ℝ)*(2*q*(2*a))) ?_ ?_
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro i hi
    have h : i.card = c := by
      rcases Finset.mem_union.mp (hI hi) with h|h <;> exact (Finset.mem_powersetCard.mp h).2
    have he : i ∉ pairs i \ W := fun he =>
      hc (h.symm.trans (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2)
    rw [allOn,Finset.prod_insert he]
    have h₃ := L80_m151 p hp (pairs i \ W)
    exact mul_le_mul (hm i hi) (h₃.2.1.trans (L80_m192 c i h W (hw i hi))) h₃.1 (by positivity)
  · have h₃ := L80_m50 hn (a := 8) (x := 1) (y := 101/100) (by norm_num) (by norm_num)
    rw [show powN n 1 = n from Real.rpow_one _] at h₃
    change q*((M.choose c:ℝ)*a) ≤ n at hv
    linarith only [h₃,hv,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*q*(2*a) by unfold a; positivity)]
theorem L80_m194 (R U : Block n) (A : Fam n) (k l : ℕ)
    (ha : A ⊆ R.powersetCard k) (hl : ∀ i ∈ A, (i ∩ U).card = l) :
    (A.card:ℝ) ≤ (U.card.choose l:ℝ)*((R.card-l).choose (k-l):ℝ) := by
  have hs : ∀ i ∈ A, i ∩ U ∈ U.powersetCard l := fun i hi =>
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hl i hi⟩
  have he : (A.card:ℝ) = ∑ i ∈ A, (1:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he,← Finset.sum_fiberwise_of_maps_to (g := fun i => i ∩ U) hs,
    ← Finset.card_powersetCard l U,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro V hv
  have hc := (Finset.mem_powersetCard.mp hv).2
  have ht := L80_m113 V R k
  rw [hc] at ht
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) ht)
  intro i hi
  obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨ha hi',by rw [← hi'']; exact Finset.inter_subset_left⟩
theorem L80_m195 (S T A : Fam n) (h : S ∩ A ⊆ T) (D : Fam n) :
    (S \ T).card ≤ ((S \ D) \ A).card + (S ∩ D).card := by
  have hs : S \ T ⊆ ((S \ D) \ A) ∪ (S ∩ D) := by
    intro e he
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp he
    by_cases hd : e ∈ D
    · exact Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨hs,hd⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hs,hd⟩, fun ha => ht (h (Finset.mem_inter.mpr ⟨hs,ha⟩))⟩))
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
theorem L80_m196 (U i : Block n) (A D : Fam n)
    (h : pairs i ∩ A ⊆ pairs U) {a : ℕ} (hd : (pairs i ∩ D).card ≤ a)
    (p : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) :
    allOn p ((pairs i \ D) \ A) ≤
      2^a*(1 / pwr (i.card.choose 2 - (i ∩ U).card.choose 2)) := by
  have h₁ := L80_m195 (pairs i) (pairs U) A h D
  have h₂ := Finset.card_sdiff_add_card_inter (pairs i) (pairs U)
  rw [← L80_m29 i U] at h₂
  have h₃ : (pairs i).card = i.card.choose 2 := Finset.card_powersetCard _ _
  have h₄ : (pairs (i ∩ U)).card = (i ∩ U).card.choose 2 := Finset.card_powersetCard _ _
  have h₅ : i.card.choose 2 - (i ∩ U).card.choose 2 ≤ ((pairs i \ D) \ A).card+a := by omega
  have h₆ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₅
  rw [pow_add] at h₆
  refine (L80_m151 p hp _).2.1.trans ?_
  unfold fair pwr
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₆]
theorem L80_m197 (R U : Block n) (k : ℕ) (I : Finset ℕ) (C : Fam n)
    (hc : C ⊆ R.powersetCard k) (hl : ∀ i ∈ C, (i ∩ U).card ∈ I)
    (A D : Fam n) (hs : ∀ i ∈ C, pairs i ∩ A ⊆ pairs U)
    {a : ℕ} (hd : ∀ i ∈ C, (pairs i ∩ D).card ≤ a)
    (p : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) :
    (∑ i ∈ C, allOn p ((pairs i \ D) \ A)) ≤
    2^a * (∑ l ∈ I, (U.card.choose l:ℝ)*((R.card-l).choose (k-l):ℝ) *
      (1/pwr (k.choose 2 - l.choose 2))) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => (i ∩ U).card) hl,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  let S := C.filter fun i => (i ∩ U).card = l
  have ht := L80_m194 R U S k l (fun _ h => hc (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  let w := (2:ℝ)^a * (1 / pwr (k.choose 2 - l.choose 2))
  have hw : 0 ≤ w := by unfold w pwr; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht hw).trans (le_of_eq (by unfold w; ring)))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  have h := L80_m196 U i A D (hs i hi) (hd i hi) p hp
  rw [(Finset.mem_powersetCard.mp (hc hi)).2,hi'] at h
  exact h
theorem L80_m198 (n m t : ℕ) {a : ℝ} (h : (m:ℝ) ≤ powN n a) :
    (m.choose t:ℝ) ≤ powN n (a*t) := by
  refine (Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_pow m t) |>.trans ?_
  rw [Nat.cast_pow,powN,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _
theorem L80_m199 (hn : cutoff ≤ n) {l : ℕ} (hl : (l:ℝ) ≤ L n)
    {j : ℕ} (hj : j ≤ l) (hj' : j ≤ 3) :
    pwr (l.choose 2) ≤ powN n (6/10*((l:ℝ)-j)+1/1000) := by
  obtain ⟨hn',hl',_⟩ := L80_m41 hn
  have h₁ : (j:ℝ) ≤ l := Nat.cast_le.mpr hj
  have h₂ : (j:ℝ) ≤ 3 := by exact_mod_cast hj'
  have h₃ : d l ≤ (6/10*((l:ℝ)-j)+1/1000)*L n := by
    rw [d,Nat.cast_choose_two]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ 6/10*L n-((l:ℝ)+j-1)/2 by linarith only [hl,hl',h₂]),
      mul_le_mul h₂ h₂ (Nat.cast_nonneg _) (by norm_num),Nat.cast_nonneg (α := ℝ) j,hl']
  have h₄ := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine (Real.log_le_log_iff (by unfold pwr; positivity)
    (by unfold powN; positivity)).mp ?_
  rw [pwr,Real.log_pow,powN,Real.log_rpow (by linarith only [hn'])]
  have h₅ := mul_le_mul_of_nonneg_right h₃ h₄.le
  rw [mul_assoc,show L n * Real.log 2 = Real.log n from div_mul_cancel₀ _ h₄.ne'] at h₅
  exact h₅
theorem L80_m200 (hn : cutoff ≤ n) (h : Dense n b y)
    {t l : ℕ} (ht : b-1 ≤ t) (hl : l < t) (hl' : t < 2*l) :
    powN n (101/100*((t:ℝ)-l)+95/100) ≤ pwr (t.choose 2 - l.choose 2) := by
  obtain ⟨hn',hL,_⟩ := L80_m41 hn
  have ht' := (L80_m46 hn h).2.2
  have hp : powN n (1998/1000) ≤ pwr t :=
    ht'.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)
  have hz := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₁ : 1998/1000*L n ≤ (t:ℝ) := by
    have hx := Real.log_le_log (by unfold powN; positivity) hp
    rw [powN,Real.log_rpow (by linarith only [hn']),pwr,Real.log_pow] at hx
    apply (mul_le_mul_iff_left₀ hz).mp
    rwa [mul_assoc,show L n*Real.log 2 = Real.log n from div_mul_cancel₀ _ hz.ne']
  have h₂ : (t:ℝ) < 2*l := by exact_mod_cast hl'
  have h₃ : (101/100*((t:ℝ)-l)+95/100)*L n ≤ d t - d l := by
    rw [d,d,Nat.cast_choose_two,Nat.cast_choose_two]
    by_cases hc : t = l+1
    · rw [hc,Nat.cast_add,Nat.cast_one] at h₁ ⊢
      linarith only [h₁,hL]
    have ha : (l:ℝ)+2 ≤ t := by exact_mod_cast (show l+2 ≤ t by omega)
    have hb : 149/100 * L n ≤ ((t:ℝ)+l-1)/2 := by linarith only [h₁,h₂,hL]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (t:ℝ)-l by linarith only [ha]),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ L n by linarith only [hL]),hL]
  refine (Real.log_le_log_iff (by unfold powN; positivity) (by unfold pwr; positivity)).mp ?_
  rw [powN,Real.log_rpow (by linarith only [hn']),pwr,Real.log_pow,
    Nat.cast_sub (Nat.choose_le_choose 2 hl.le)]
  have h₄ := mul_le_mul_of_nonneg_right h₃ hz.le
  rw [mul_assoc,show L n * Real.log 2 = Real.log n from div_mul_cancel₀ _ hz.ne'] at h₄
  exact h₄
theorem L80_m201 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M)
    {t s l j : ℕ} (ht : t ≤ b) (hs : s ≤ b) (hl : 2*l ≤ t)
    (hj : j ≤ l) (hj' : j ≤ 3) :
    (s.choose l:ℝ)*((M-l).choose (t-l):ℝ)*(1/pwr (t.choose 2-l.choose 2)) ≤
      nu M t * powN n (-998/1000*j+1/1000) := by
  have hn' := (L80_m41 hn).1
  have hs' : (s:ℝ) ≤ powN n (1/1000) := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hs,L80_m123 hn h |>.1,Nat.cast_nonneg (α := ℝ) b]
  have hl' : (l:ℝ) ≤ L n := by
    have hx : 2*(l:ℝ) ≤ b := by exact_mod_cast (show 2*l ≤ b by omega)
    linarith only [hx,(L80_m46 hn h).2.1]
  have he : 1/pwr (t.choose 2-l.choose 2) = (2:ℝ)^(-d t)*pwr (l.choose 2) := by
    rw [div_eq_iff (by unfold pwr; positivity),mul_assoc,pwr,pwr,← pow_add,
      Nat.add_sub_of_le (Nat.choose_le_choose 2 (show l ≤ t by omega))]
    exact (L80_m104 t).symm
  rw [he]
  refine (mul_le_mul (mul_le_mul (L80_m198 n s l hs') (L80_m124 hn h hM ht (by omega : l ≤ t))
    (by positivity) (by unfold powN; positivity)) (mul_le_mul_of_nonneg_left
    (L80_m199 hn hl' hj hj') (by positivity : 0 ≤ (2:ℝ)^(-d t)))
    (by unfold pwr; positivity) (by unfold powN; positivity)).trans ?_
  rw [show ∀ x u v a w : ℝ, x*(u*v)*(a*w) = u*a*(x*v*w) by intros; ring,
      L80_m43 hn',L80_m43 hn']
  exact mul_le_mul_of_nonneg_left (L80_m49 hn (by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hj])) (by positivity)
theorem L80_m202 (hn : cutoff ≤ n) (h : Dense n b y) (hM : M ≤ n)
    {t s l : ℕ} (ht : b-1 ≤ t) (hs : s ≤ b) (hl : l ≤ t) :
    (s.choose l:ℝ)*((M-l).choose (t-l):ℝ) ≤
      powN n (1/1000*((t:ℝ)-l+1)+((t:ℝ)-l)) := by
  have hb : (b:ℝ) ≤ powN n (1/1000) := by
    linarith only [(L80_m123 hn h).1,Nat.cast_nonneg (α := ℝ) b]
  by_cases hx : l ≤ b
  · have h₁ := (Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_choose l hs)
    rw [← Nat.choose_symm hx] at h₁
    have h₂ := L80_m198 n (M-l) (t-l) (a := 1)
      (by rw [show powN n 1 = n from Real.rpow_one _]; exact Nat.cast_le.mpr (by omega))
    refine (mul_le_mul (h₁.trans (L80_m198 n b (b-l) hb)) h₂
      (Nat.cast_nonneg _) (by unfold powN; positivity)).trans ?_
    rw [L80_m43 (L80_m41 hn).1,Nat.cast_sub hx,Nat.cast_sub hl]
    exact L80_m49 hn (by
      have hh : (b:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast (show b ≤ t+1 by omega)
      linarith only [hh])
  · rw [Nat.choose_eq_zero_of_lt (show s < l by omega),Nat.cast_zero,zero_mul]
    unfold powN; positivity
theorem L80_m203 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M) (hm : M ≤ n)
    {t s j : ℕ} (ht : b-1 ≤ t) (ht' : t ≤ b) (hs : s ≤ b) (hj : j ≤ 3)
    (I : Finset ℕ) (hi : ∀ l ∈ I, j ≤ l ∧ l ≤ t)
    {w z x a : ℝ} (hw : 0 ≤ w) (hz : w * nu M t ≤ powN n z) (hx : w ≤ powN n x)
    (ha : z-998/1000*j+4/1000 ≤ a) (ha' : x-93/100 ≤ a)
    (he : t ∈ I → x+4/1000 ≤ a) :
    4*w * (∑ l ∈ I, (s.choose l:ℝ)*((M-l).choose (t-l):ℝ) *
      (1/pwr (t.choose 2 - l.choose 2))) ≤ powN n a := by
  have hn' := (L80_m41 hn).1
  have hc : (I.card:ℝ) ≤ powN n (1/1000) := by
    have h₁ : I ⊆ Finset.range (b+1) :=
      fun l hl => Finset.mem_range.mpr (by have hh := (hi l hl).2; omega)
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card h₁)
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at h₂
    linarith only [h₂,(L80_m123 hn h).1,Nat.cast_nonneg (α := ℝ) b]
  rw [mul_assoc,Finset.mul_sum]
  refine le_trans (b := 4 * ((I.card:ℝ)*powN n (a-2/1000))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro l hl
    obtain ⟨hjl,hlt⟩ := hi l hl
    by_cases hsmall : 2*l ≤ t
    · refine (mul_le_mul_of_nonneg_left (L80_m201 hn h hM ht' hs hsmall hjl hj) hw).trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hz (by unfold powN; positivity :
        0 ≤ powN n (-998/1000*j+1/1000))).trans ?_
      rw [L80_m43 hn']
      exact L80_m49 hn (by linarith only [ha])
    have hu := L80_m202 hn h hm ht hs hlt
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ (by unfold pwr; positivity)]
    refine (mul_le_mul hx hu (by positivity) (by unfold powN; positivity)).trans ?_
    rw [L80_m43 hn']
    rcases hlt.eq_or_lt with heq|hle
    · subst l
      rw [Nat.sub_self,pwr,pow_zero,mul_one]
      exact L80_m49 hn (by linarith only [he hl])
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (L80_m200 hn h ht hle (by omega)) (by unfold powN; positivity))
      rw [L80_m43 hn']
      exact L80_m49 hn (by linarith only [ha',Nat.cast_le (α := ℝ) |>.mpr hle.le])
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (show 0 ≤ powN n (a-2/1000) by unfold powN; positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [L80_m43 hn']
    exact L80_m50 hn (by norm_num) (by linarith)
theorem L80_m204 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (U : Block n) (hu : U.card ≤ b) (H W C : Fam n) (hc : C ⊆ ordinary b H)
    (hw : ∀ i ∈ C, (pairs i ∩ W).card ≤ 1)
    {j : ℕ} (hj : j ≤ 3) (hl : ∀ i ∈ C, j ≤ (i ∩ U).card ∧ (i ∩ U).card < b)
    (A : Fam n) (hs : ∀ i ∈ C, pairs i ∩ A ⊆ pairs U)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {a : ℝ} (ha : 146/100-998/1000*j+4/1000 ≤ a) (ha' : -93/100 ≤ a) :
    (∑ i ∈ C, allOn p ((free H i \ W) \ A)) ≤ powN n a := by
  let I := Finset.Ico j b
  have h₀ (i) (hi : i ∈ C) : (pairs i ∩ inside H).card ≤ 1 := by
    obtain ⟨ht,hx⟩ := Finset.mem_sdiff.mp (hc hi)
    by_contra! hh
    exact hx (Finset.mem_filter.mpr ⟨ht,hh⟩)
  have h₁ : C ⊆ (Finset.univ : Block n).powersetCard b := fun _ hi =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hc hi)).1).1
  have hd (i) (hi : i ∈ C) : (pairs i ∩ (inside H ∪ W)).card ≤ 2 := by
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h₀ i hi) (hw i hi))
  have h₁ := L80_m197 _ U b I C h₁ (fun i hi => Finset.mem_Ico.mpr (hl i hi)) A
    (inside H ∪ W) hs hd p hp
  rw [Finset.card_univ,Fintype.card_fin] at h₁
  have h₂ := L80_m203 hn h (M := n) (by omega) le_rfl (Nat.sub_le b 1) le_rfl hu hj I
    (fun l hl => ⟨(Finset.mem_Ico.mp hl).1,(Finset.mem_Ico.mp hl).2.le⟩)
    (w := 1) (x := 0) (z := 146/100) (by norm_num)
    (by rw [one_mul,h.2.1]; exact L80_m49 hn (by linarith only [hy]))
    (by rw [powN,Real.rpow_zero]) ha (by linarith only [ha']) (by simp [I])
  have he (i : Block n) : free H i \ W = pairs i \ (inside H ∪ W) := by
    ext e
    simp only [free,Finset.mem_sdiff,Finset.mem_union]
    tauto
  simp only [he]
  exact h₁.trans (by norm_num at h₂ ⊢; exact h₂)
theorem L80_m205 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M) (hm : M ≤ n)
    (U : Block n) (hu : U.card ≤ b) (R : Block n) (hr : R.card = M)
    (W C : Fam n) (hc : C ⊆ R.powersetCard (b-1))
    (hw : ∀ i ∈ C, (pairs i ∩ W).card ≤ 1)
    {j : ℕ} (hj : j ≤ 3) (hl : ∀ i ∈ C, j ≤ (i ∩ U).card)
    (A : Fam n) (hs : ∀ i ∈ C, pairs i ∩ A ⊆ pairs U) (hi : ∀ i ∈ C, i ∉ A)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ powN n (-817/1000)) (hv : q*nu M (b-1) ≤ n)
    (ht : ∀ i ∈ C, p i ≤ 2*q) {a : ℝ}
    (ha : 1-998/1000*j+4/1000 ≤ a) (ha' : -817/1000-93/100 ≤ a)
    (he : ∀ i ∈ C, (i ∩ U).card = b-1 → -813/1000 ≤ a) :
    (∑ i ∈ C, allOn p (insert i (pairs i \ W) \ A)) ≤ powN n a := by
  let I := C.image (fun i => (i ∩ U).card)
  have h₁ := L80_m197 R U (b-1) I C hc
    (fun i hi => Finset.mem_image_of_mem _ hi) A W hs hw p hp
  rw [hr,pow_one] at h₁
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*q by positivity)).trans (le_trans ?_ (L80_m203 hn h hM hm le_rfl (Nat.sub_le b 1) hu hj I ?_ hq
    (z := 1) (by rw [show powN n 1 = n from Real.rpow_one _]; exact hv) hq' ha ha' ?_)))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i h' => ?_
    have hne : i ∉ ((pairs i \ W) \ A) := by
      intro he
      exact L80_m86 hn h (((Finset.mem_powersetCard.mp (hc h')).2).symm.trans
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1).2)
    have he : insert i (pairs i \ W) \ A = insert i ((pairs i \ W) \ A) := by
      ext e
      by_cases h : e = i
      · subst e; simp [hi i h']
      · simp [h]
    rw [he,allOn,Finset.prod_insert hne]
    exact mul_le_mul_of_nonneg_right (ht i h') (L80_m151 p hp _).1
  · exact le_of_eq (by ring)
  · intro l h'
    obtain ⟨i,hc',rfl⟩ := Finset.mem_image.mp h'
    exact ⟨hl i hc',(Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.mem_powersetCard.mp (hc hc')).2.le⟩
  · intro h'
    obtain ⟨i,hc',he'⟩ := Finset.mem_image.mp h'
    linarith only [he i hc' he']
theorem L80_m206 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M) (hm : M ≤ n)
    (U : Block n) (hu : U.card ≤ b) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (W C : Fam n) (hc : C ⊆ R.powersetCard (b-1) ∪ T.powersetCard (b-1))
    (hw : ∀ i ∈ C, (pairs i ∩ W).card ≤ 1)
    {j : ℕ} (hj : j ≤ 3) (hl : ∀ i ∈ C, j ≤ (i ∩ U).card)
    (A : Fam n) (hs : ∀ i ∈ C, pairs i ∩ A ⊆ pairs U) (hi : ∀ i ∈ C, i ∉ A)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ powN n (-817/1000)) (hv : q*nu M (b-1) ≤ n)
    (ht' : ∀ i ∈ C, p i ≤ 2*q) {a : ℝ}
    (ha : 1-998/1000*j+5/1000 ≤ a) (ha' : -174/100 ≤ a)
    (he : ∀ i ∈ C, (i ∩ U).card = b-1 → -81/100 ≤ a) :
    (∑ i ∈ C, allOn p (insert i (pairs i \ W) \ A)) ≤ powN n a := by
  have go (V : Block n) (hV : V.card = M) (D : Fam n) (hd : D ⊆ C)
      (hd' : D ⊆ V.powersetCard (b-1)) :
      (∑ i ∈ D, allOn p (insert i (pairs i \ W) \ A)) ≤ powN n (a-1/1000) :=
    L80_m205 hn h hM hm U hu V hV W D hd' (fun i h' => hw i (hd h')) hj
      (fun i h' => hl i (hd h')) A (fun i h' => hs i (hd h')) (fun i h' => hi i (hd h'))
      p hp hq hq' hv (fun i h' => ht' i (hd h')) (by linarith only [ha])
      (by linarith only [ha']) (fun i h' e => by linarith only [he i (hd h') e])
  let D := C ∩ R.powersetCard (b-1)
  have hd : D ⊆ C := Finset.inter_subset_left
  have h₁ := go R hr D hd Finset.inter_subset_right
  have h₂ := go T ht (C \ D) Finset.sdiff_subset (by
    intro i hi
    obtain ⟨hi',hi''⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (hc hi')).resolve_left (fun e => hi'' (Finset.mem_inter.mpr ⟨hi',e⟩)))
  rw [← Finset.sum_sdiff hd]
  linarith only [h₁,h₂,L80_m50 hn (x := a-1/1000) (y := a) (a := 2) (by norm_num) (by linarith)]
theorem L80_m207 (p : Block n → ℝ) (X Y : Fam n) :
    allOn p X * allOn p (Y \ X) = allOn p (X ∪ Y) := by
  have h : (X ∪ Y) \ X = Y \ X := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  unfold allOn
  rw [mul_comm,← h]
  exact Finset.prod_sdiff (Finset.subset_union_left (s₂ := Y))
def L80_m208 (A : Fam n → Prop) (P : (Fam n → ℝ) → ℝ) :=
  ∃ (β : Type) (S : Finset β) (e : β → Fam n), A = L80_m77 S e ∧
    ∀ f, (∑ i ∈ S, f (e i)) = P f
theorem L80_m209 {β : Type} (S : Finset β) (e : β → Fam n) :
    L80_m208 (L80_m77 S e) (fun f => ∑ i ∈ S, f (e i)) :=
  ⟨β,S,e,rfl,fun _ => rfl⟩
theorem L80_m210 {β γ : Type} (S : Finset β) (T : Finset γ)
    (e : β → Fam n) (f : γ → Fam n) :
    (fun R => L80_m77 S e R ∧ L80_m77 T f R) =
    L80_m77 (S.disjSum T) (Sum.elim e f) := by
  funext R
  apply propext
  constructor
  · rintro ⟨a,b⟩ (i | j) h
    · exact a i (by simpa using h)
    · exact b j (by simpa using h)
  · intro a
    exact ⟨fun i hi => a (.inl i) (by simpa),fun j hj => a (.inr j) (by simpa)⟩
theorem L80_m211 {A B : Fam n → Prop} {P Q : (Fam n → ℝ) → ℝ}
    (ha : L80_m208 A P) (hb : L80_m208 B Q) :
    L80_m208 (fun R => A R ∧ B R) (fun f => P f + Q f) := by
  obtain ⟨β,S,e,rfl,he⟩ := ha
  obtain ⟨γ,T,f,rfl,hf⟩ := hb
  refine ⟨β ⊕ γ,S.disjSum T,Sum.elim e f,L80_m210 S T e f,?_⟩
  intro g
  rw [Finset.sum_disjSum]
  exact congrArg₂ (· + ·) (he g) (hf g)
def L80_m212 (p : Block n → ℝ) (x y : Fam n) : ℝ :=
  if Disjoint y x then 0 else allOn p (x ∪ y)
def L80_m213 (p : Block n → ℝ) (x y : Fam n) : ℝ :=
  if Disjoint y x then 0 else allOn p (y \ x)
def L80_m214 (p : Block n → ℝ) (x y : Fam n) : ℝ :=
  allOn p (x ∪ y) - allOn p x * allOn p y
theorem L80_m215 (p : Block n → ℝ) (U V : Fam n) :
    allOn p U * L80_m213 p U V = L80_m212 p U V ∧
    (if ¬Disjoint V U then L80_m214 p U V else 0) = L80_m214 p U V := by
  unfold L80_m213 L80_m212 L80_m214
  by_cases h : Disjoint V U
  · simp [h,allOn,Finset.prod_union h.symm]
  · simp [h,L80_m207]
theorem L80_m216 {β γ : Type} (S : Finset β) (T : Finset γ)
    (e : β → Fam n) (f : γ → Fam n) (U : Fam n) :
    let N := (S.disjSum T).filter fun j => ¬Disjoint (Sum.elim e f j) U
    let D := (S.filter fun j => ¬Disjoint (e j) U).disjSum (∅ : Finset γ)
    D ⊆ N ∧ N \ D = (∅ : Finset β).disjSum (T.filter fun j => ¬Disjoint (f j) U) := by
  intro N D
  constructor
  · rintro (i|i) h <;> simp [D,N] at h ⊢; assumption
  · ext (i|i) <;> simp [D,N]
theorem L80_m217 (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    {A B : Fam n → Prop} {P Q : (Fam n → ℝ) → ℝ}
    (ha : L80_m208 A P) (hb : L80_m208 B Q) (U : Fam n) :
    probBits p (fun R => (A R ∧ B R) ∧ ¬U ⊆ R) ≤
      Real.exp (-allOn p U + P (L80_m214 p U) + allOn p U * P (L80_m213 p U)^2 +
        3*Q (L80_m212 p U)) * probBits p (fun R => A R ∧ B R) := by
  obtain ⟨β,S,e,rfl,he⟩ := ha
  obtain ⟨γ,T,f,rfl,hf⟩ := hb
  let Z := S.disjSum T
  let E := Sum.elim e f
  let N := Z.filter fun j => ¬Disjoint (E j) U
  let D := (S.filter fun j => ¬Disjoint (e j) U).disjSum (∅ : Finset γ)
  obtain ⟨hD,hN⟩ := L80_m216 S T e f U
  have hA := L80_m210 S T e f
  change probBits p (fun R => (fun R => L80_m77 S e R ∧ L80_m77 T f R) R ∧ _) ≤ _
  rw [hA]
  have hr : (∑ i ∈ D, allOn p (E i \ U)) = P (L80_m213 p U) := by
    rw [Finset.sum_disjSum,Finset.sum_empty,add_zero,Finset.sum_filter,← he]
    simp [E,L80_m213]
  have hs : allOn p U * (∑ i ∈ N \ D, allOn p (E i \ U)) = Q (L80_m212 p U) := by
    rw [hN,Finset.sum_disjSum,Finset.sum_empty,zero_add,Finset.sum_filter,← hf,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simpa [L80_m213,E] using (L80_m215 p U (f i)).1
  have hc : (∑ i ∈ D, L80_m214 p U (E i)) = P (L80_m214 p U) := by
    rw [Finset.sum_disjSum,Finset.sum_empty,add_zero,Finset.sum_filter,← he]
    exact Finset.sum_congr rfl fun i _ => (L80_m215 p U (e i)).2
  have hv := L80_m78 p hp Z E U D (hD.trans (Finset.filter_subset _ _))
    (fun _ hi => (Finset.mem_filter.mp (hD hi)).2)
  rw [← hc,← hs,← hr, mul_left_comm 3,add_assoc (-allOn p U + _),← mul_add]
  exact hv
theorem L80_m218 {β : Type} (p : Block n → ℝ)
    (A : Fam n → Prop) (I : Finset β) (e : β → Fam n) (z : β → ℝ) (r : β → ℕ)
    (step : ∀ i ∈ I, ∀ J ⊆ I, i ∉ J → (∀ j ∈ J, r i ≤ r j) →
      let B := fun R => A R ∧ L80_m77 J e R
      probBits p (fun R => B R ∧ ¬e i ⊆ R) ≤ Real.exp (z i) * probBits p B) :
    probBits p (fun R => A R ∧ L80_m77 I e R) ≤
      Real.exp (∑ i ∈ I, z i) * probBits p A := by
  suffices h : ∀ J ⊆ I, probBits p (fun R => A R ∧ L80_m77 J e R) ≤
      Real.exp (∑ i ∈ J, z i) * probBits p A from h I (Finset.Subset.refl I)
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro hJ
    rcases J.eq_empty_or_nonempty with h | h
    · simp [h,L80_m77]
    obtain ⟨i,hi,hr⟩ := Finset.exists_min_image J r h
    let K := J.erase i
    have hk : K ⊆ J := Finset.erase_subset _ _
    have hv := step i (hJ hi) K (hk.trans hJ) (Finset.notMem_erase _ _) (fun j hj => hr j (hk hj))
    have ht := ih K (Finset.erase_ssubset hi) (hk.trans hJ)
    have eq : (fun R => A R ∧ L80_m77 J e R) =
        fun R => (A R ∧ L80_m77 K e R) ∧ ¬e i ⊆ R := by
      funext R
      apply propext
      refine ⟨fun h => ⟨⟨h.1,fun j hj => h.2 j (hk hj)⟩,h.2 i hi⟩,fun h => ⟨h.1.1,?_⟩⟩
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ h.2
      · exact h.1.2 j (Finset.mem_erase.mpr ⟨he,hj⟩)
    rw [eq,← Finset.add_sum_erase J z hi, Real.exp_add,mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
theorem L80_m219 {β : Type} (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    (A : Fam n → Prop) (ha : ∀ R S, R ⊆ S → A S → A R)
    (I : Finset β) (e : β → Fam n) (he : ∀ i ∈ I, allOn p (e i) ≤ 1/2) :
    Real.exp (∑ i ∈ I, (-allOn p (e i) - 2*(allOn p (e i))^2)) * probBits p A ≤
      probBits p (fun R => A R ∧ L80_m77 I e R) := by
  induction I using Finset.induction_on with
  | empty => simp [L80_m77]
  | @insert i J hi ih =>
    let B := fun R => A R ∧ L80_m77 J e R
    have hb (R S) (hs : R ⊆ S) (h : B S) : B R :=
      ⟨ha R S hs h.1,fun j hj h' => h.2 j hj (h'.trans hs)⟩
    have hv := L80_m79 p hp B hb (e i) (he i (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hi,Real.exp_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih fun _ h => he _ (Finset.mem_insert_of_mem h))
      (Real.exp_pos _).le).trans (hv.trans (L80_m69 p hp _ _ ?_))
    rintro R ⟨⟨ha,hJ⟩,hi⟩
    refine ⟨ha,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    · exact hJ _ hj
theorem L80_m220 (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    (x y : Fam n) : 0 ≤ L80_m212 p x y := by
  unfold L80_m212
  split
  · exact le_rfl
  · exact (L80_m73 p hp _).1
theorem L80_m221 {β : Type} [DecidableEq β] (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    {A : Fam n → Prop} {P : (Fam n → ℝ) → ℝ} (ha : L80_m208 A P)
    (I : Finset β) (e : β → Fam n) :
    probBits p (fun R => A R ∧ L80_m77 I e R) ≤
      Real.exp (-(∑ i ∈ I, allOn p (e i)) + 3*((∑ i ∈ I, P (L80_m212 p (e i))) +
        ∑ i ∈ I, ∑ j ∈ I.erase i, L80_m212 p (e i) (e j))) * probBits p A := by
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply L80_m218 p A I e _ (fun _ => 0)
  intro i hi J hj hn _
  have h := L80_m217 p hp (L80_m209 (∅ : Finset Unit) (fun _ => (∅ : Fam n)))
    (L80_m211 ha (L80_m209 J e)) (e i)
  have hz : L80_m77 (∅ : Finset Unit) (fun _ => (∅ : Fam n)) = fun _ => True := by
    funext; simp [L80_m77]
  simp only [hz,true_and,Finset.sum_empty,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => L80_m220 p hp _ (e j)))) (by norm_num))))
        (L80_m68 p hp _))
  exact fun j h => Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ h),hj h⟩
def L80_m222 (p : Block n → ℝ) (U V : Fam n) : ℝ :=
  if (V ∩ U).card = 1 then 0 else L80_m212 p U V
theorem L80_m223 (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (U : Fam n) (I J G : Fam n) (g : Block n → Fam n)
    (hj : J ⊆ I) (hg : ∀ j ∈ J, (g j ∩ U).card = 1 → j ∈ G) :
    let T := J.filter fun j => (g j ∩ U).card = 1
    let B := J.filter fun j => (g j ∩ U).card ≠ 1
    (∑ j ∈ T, L80_m214 p U (g j)) ≤ ∑ j ∈ G, L80_m214 p U (g j) ∧
    (∑ j ∈ T, L80_m213 p U (g j)) ≤
      ∑ j ∈ I with (g j ∩ U).card = 1, allOn p (g j \ U) ∧
    (∑ j ∈ B, L80_m212 p U (g j)) ≤ ∑ j ∈ I, L80_m222 p U (g j) := by
  intro T B
  have hp' (i) : 0 ≤ p i ∧ p i < 1 := ⟨(hp i).1,(hp i).2.trans_lt (by norm_num)⟩
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg
    (fun j h => hg j (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
    (fun j _ _ => (L80_m152 p hp U (g j)).1),?_,?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hj) (fun j _ _ => (L80_m73 p hp' _).1))
    refine Finset.sum_le_sum ?_
    intro j _
    unfold L80_m213
    split
    · exact (L80_m73 p hp' _).1
    · exact le_rfl
  · rw [Finset.sum_filter]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hj
      (f := fun j => L80_m222 p U (g j)) ?_)
    · exact le_of_eq (Finset.sum_congr rfl fun j _ => by
        by_cases h : (g j ∩ U).card = 1 <;> simp [L80_m222,h])
    intro j _ _
    unfold L80_m222
    split
    · exact le_rfl
    · exact L80_m220 p hp' _ _
theorem L80_m224 (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    {A B : Fam n → Prop} {P Q : (Fam n → ℝ) → ℝ}
    (ha : L80_m208 A P) (hb : L80_m208 B Q)
    (U : Fam n) (J : Fam n) (g : Block n → Fam n) :
    let Y := J.filter fun j => (g j ∩ U).card = 1
    let Z := J.filter fun j => (g j ∩ U).card ≠ 1
    let C := fun R => (A R ∧ B R) ∧ L80_m77 J g R
    probBits p (fun R => C R ∧ ¬U ⊆ R) ≤
      Real.exp (-allOn p U + (P (L80_m214 p U) + ∑ j ∈ Y, L80_m214 p U (g j)) +
        allOn p U * (P (L80_m213 p U) + ∑ j ∈ Y, L80_m213 p U (g j))^2 +
        3*(Q (L80_m212 p U) + ∑ j ∈ Z, L80_m212 p U (g j))) * probBits p C := by
  intro Y Z C
  have hc : C = fun R => (A R ∧ L80_m77 Y g R) ∧ (B R ∧ L80_m77 Z g R) := by
    funext R
    apply propext
    refine ⟨fun h => ⟨⟨h.1.1,fun _ hj => h.2 _ (Finset.mem_filter.mp hj).1⟩,
      h.1.2,fun _ hj => h.2 _ (Finset.mem_filter.mp hj).1⟩,?_⟩
    rintro ⟨⟨a,u⟩,b,v⟩
    refine ⟨⟨a,b⟩,fun j hj => ?_⟩
    by_cases h : (g j ∩ U).card = 1
    · exact u j (Finset.mem_filter.mpr ⟨hj,h⟩)
    · exact v j (Finset.mem_filter.mpr ⟨hj,h⟩)
  rw [hc]
  exact L80_m217 p hp (L80_m211 ha (L80_m209 Y g)) (L80_m211 hb (L80_m209 Z g)) U
theorem L80_m225 (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {B : Fam n → Prop} {Q : (Fam n → ℝ) → ℝ} (hb : L80_m208 B Q)
    (O I : Fam n) (e g : Block n → Fam n) (t : ℝ)
    (hr : ∀ i ∈ I, (∑ j ∈ O, L80_m213 p (g i) (e j)) +
      (∑ j ∈ I with (g j ∩ g i).card = 1, allOn p (g j \ g i)) ≤ t) :
    let r := fun i => (Fintype.equivFin (Block n) i).val
    let G := fun i => I.filter fun j => r i < r j ∧ (g j ∩ g i).card = 1
    let A := fun R => L80_m77 O e R ∧ B R
    probBits p (fun R => A R ∧ L80_m77 I g R) ≤
      Real.exp (-(∑ i ∈ I, allOn p (g i)) +
        ((∑ i ∈ I, ∑ j ∈ O, L80_m214 p (g i) (e j)) +
         (∑ i ∈ I, ∑ j ∈ G i, L80_m214 p (g i) (g j))) +
        (∑ i ∈ I, allOn p (g i)) * t^2 +
        3*((∑ i ∈ I, Q (L80_m212 p (g i))) +
          ∑ i ∈ I, ∑ j ∈ I.erase i, L80_m222 p (g i) (g j))) * probBits p A := by
  intro r G A
  have hp' (i) : 0 ≤ p i ∧ p i < 1 := ⟨(hp i).1,(hp i).2.trans_lt (by norm_num)⟩
  simp only [← Finset.sum_neg_distrib,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply L80_m218 p A I g _ r
  intro i hi J hj hn hlt
  have hk : J ⊆ I.erase i := fun j h => Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ h),hj h⟩
  have hg (j) (h : j ∈ J) (h' : (g j ∩ g i).card = 1) : j ∈ G i := by
    refine Finset.mem_filter.mpr ⟨hj h,lt_of_le_of_ne (hlt j h) ?_,h'⟩
    intro he
    exact hn ((Fintype.equivFin (Block n)).injective (Fin.ext he) ▸ h)
  obtain ⟨hc,hq,hs⟩ := L80_m223 p hp (g i) _ J (G i) g hk hg
  have hq' := hq.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.erase_subset i I))
    (fun _ _ _ => (L80_m73 p hp' _).1))
  have h₀ (U V : Fam n) : 0 ≤ L80_m213 p U V := by
    unfold L80_m213
    split
    · exact le_rfl
    · exact (L80_m73 p hp' _).1
  refine (L80_m224 p hp' (L80_m209 O e) hb (g i) J g).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (L80_m68 p hp' _))
  exact add_le_add (add_le_add (add_le_add le_rfl (add_le_add le_rfl hc))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg (Finset.sum_nonneg fun _ _ => h₀ _ _) (Finset.sum_nonneg fun _ _ => h₀ _ _))
      ((add_le_add le_rfl hq').trans (hr i hi)) _) (L80_m73 p hp' _).1))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (by norm_num))
theorem L80_m226 {a b c x y : ℝ} (h : a ≤ Real.exp x * b) (g : b ≤ Real.exp y * c) :
    a ≤ Real.exp (x+y)*c := by
  rw [Real.exp_add,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le)
def L80_m227 {β : Type} (p : Block n → ℝ) (O X C D I : Fam n) (T : Finset β)
    (e f g : Block n → Fam n) (t : β → Fam n) : Prop :=
  let r := fun i => (Fintype.equivFin (Block n) i).val
  let G := fun i => I.filter fun j => r i < r j ∧ (g j ∩ g i).card = 1
  let A := fun R => L80_m77 O e R ∧ L80_m77 X e R
  let B := fun R => (((A R ∧ L80_m77 C f R) ∧ L80_m77 T t R) ∧ L80_m77 D g R) ∧ L80_m77 I g R
  probBits p B ≤
    Real.exp (-(∑ i ∈ C, allOn p (f i)) - (∑ i ∈ T, allOn p (t i)) -
      (∑ i ∈ D, allOn p (g i)) - (∑ i ∈ I, allOn p (g i)) +
      (∑ i ∈ I, ∑ j ∈ O, L80_m214 p (g i) (e j)) +
      (∑ i ∈ I, ∑ j ∈ G i, L80_m214 p (g i) (g j)) + eps n/20) * probBits p A
theorem L80_m228 {α β : Type} (p : Block n → ℝ) (S : Finset α) (T : Finset β)
    (f : α → Fam n) (g : β → Fam n) :
    (∑ i ∈ S, ∑ j ∈ T, L80_m212 p (f i) (g j)) =
    (∑ j ∈ T, ∑ i ∈ S, L80_m212 p (g j) (f i)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold L80_m212
  simp only [disjoint_comm (a := g i), Finset.union_comm (f j)]
theorem L80_m229 {β : Type} [DecidableEq β] (hn : cutoff ≤ n) (O X C D I : Fam n) (T : Finset β)
    (e f g : Block n → Fam n) (t : β → Fam n)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (mI : (∑ i ∈ I, allOn p (g i)) ≤ powN n (101/100))
    (hr : ∀ i ∈ I, (∑ j ∈ O, L80_m213 p (g i) (e j)) +
      (∑ j ∈ I with (g j ∩ g i).card = 1, allOn p (g j \ g i)) ≤ powN n (-51/100))
    (hCO : (∑ i ∈ C, (∑ j ∈ O, L80_m212 p (f i) (e j))) ≤ powN n (-2/100))
    (hXC : (∑ i ∈ C, (∑ j ∈ X, L80_m212 p (f i) (e j))) ≤ powN n (-2/100))
    (hTO : (∑ i ∈ T, (∑ j ∈ O, L80_m212 p (t i) (e j))) ≤ powN n (-2/100))
    (hTX : (∑ i ∈ T, (∑ j ∈ X, L80_m212 p (t i) (e j))) ≤ powN n (-2/100))
    (hDO : (∑ i ∈ D, (∑ j ∈ O, L80_m212 p (g i) (e j))) ≤ powN n (-2/100))
    (hDX : (∑ i ∈ D, (∑ j ∈ X, L80_m212 p (g i) (e j))) ≤ powN n (-2/100))
    (hIX : (∑ i ∈ I, (∑ j ∈ X, L80_m212 p (g i) (e j))) ≤ powN n (-2/100))
    (hCC : (∑ i ∈ C, ∑ j ∈ C.erase i, L80_m212 p (f i) (f j)) ≤ powN n (-2/100))
    (hTC : (∑ i ∈ T, (∑ j ∈ C, L80_m212 p (t i) (f j))) ≤ powN n (-2/100))
    (hCD : (∑ i ∈ C, (∑ j ∈ D, L80_m212 p (f i) (g j))) ≤ powN n (-2/100))
    (hCI : (∑ i ∈ C, (∑ j ∈ I, L80_m212 p (f i) (g j))) ≤ powN n (-2/100))
    (hTT : (∑ i ∈ T, ∑ j ∈ T.erase i, L80_m212 p (t i) (t j)) ≤ powN n (-2/100))
    (hTD : (∑ i ∈ T, (∑ j ∈ D, L80_m212 p (t i) (g j))) ≤ powN n (-2/100))
    (hTI : (∑ i ∈ T, (∑ j ∈ I, L80_m212 p (t i) (g j))) ≤ powN n (-2/100))
    (hDD : (∑ i ∈ D, ∑ j ∈ D.erase i, L80_m212 p (g i) (g j)) ≤ powN n (-2/100))
    (hDI : (∑ i ∈ D, (∑ j ∈ I, L80_m212 p (g i) (g j))) ≤ powN n (-2/100))
    (hII : (∑ i ∈ I, ∑ j ∈ I.erase i, L80_m222 p (g i) (g j)) ≤ powN n (-2/100))
    : L80_m227 p O X C D I T e f g t := by
  unfold L80_m227
  intro r G A B
  have hp' (i) : 0 ≤ p i ∧ p i < 1 := ⟨(hp i).1,(hp i).2.trans_lt (by norm_num)⟩
  have x := L80_m209 X e
  have a := L80_m211 (L80_m209 O e) x
  have c := L80_m209 C f
  have y := L80_m209 T t
  have d := L80_m209 D g
  have h₁ := L80_m221 p hp' a C f
  have h₂ := L80_m221 p hp' (L80_m211 a c) T t
  have h₃ := L80_m221 p hp' (L80_m211 (L80_m211 a c) y) D g
  have h₄ := L80_m225 p hp (L80_m211 (L80_m211 (L80_m211 x c) y) d) O I e g _ hr
  dsimp only at h₄
  simp only [and_assoc] at h₁ h₂ h₃ h₄
  have h := L80_m226 h₄ (L80_m226 h₃ (L80_m226 h₂ h₁))
  dsimp only [B,A]
  simp only [and_assoc]
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (L80_m68 p hp' _))
  have hs := mul_le_mul_of_nonneg_right mI (sq_nonneg (powN n (-51/100)))
  rw [sq (powN n _),L80_m43 (L80_m41 hn).1,L80_m43 (L80_m41 hn).1] at hs
  have hs' := hs.trans (L80_m49 hn (y := -1/100) (by norm_num))
  rw [← L80_m43 (L80_m41 hn).1] at hs'
  have h₅ := L80_m50 hn (a := 64) (x := -2/100) (y := -1/100) (by norm_num) (by norm_num)
  have h₆ := (L80_m50 hn (a := 10) (x := -1/100) (y := -1/1000)
    (by norm_num) (by norm_num)).trans (L80_m56 hn le_rfl)
  rw [L80_m228 p C D] at hCD
  rw [L80_m228 p C I] at hCI
  rw [L80_m228 p T D] at hTD
  rw [L80_m228 p T I] at hTI
  rw [L80_m228 p D I] at hDI
  dsimp only [G,r]
  simp only [Finset.sum_add_distrib,sq]
  linarith only [show 0 ≤ powN n (-2/100) by unfold powN; positivity,h₅,h₆,hs',
    hCO,hXC,hTO,hTX,hDO,hDX,hIX,hCC,hTC,hCD,hCI,hTT,hTD,hTI,hDD,hDI,hII]
theorem L80_m230 {α β : Type} (hn : cutoff ≤ n) (p : Block n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (S : Finset α) (V : α → Finset β) (f : α → Fam n) (g : β → Fam n)
    (F : Fam n → Fam n → ℝ)
    (hu : ∀ X Y, F X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y))
    {x y : ℝ} (hx : (∑ i ∈ S, allOn p (f i)) ≤ powN n x)
    (hy : x+y ≤ -2/100)
    (hc : ∀ i ∈ S, (∑ j ∈ V i with 0 < F (f i) (g j), allOn p (g j \ f i)) ≤ powN n y) :
    (∑ i ∈ S, ∑ j ∈ V i, F (f i) (g j)) ≤ powN n (-2/100) := by
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ powN n y by unfold powN; positivity)
  rw [L80_m43 (L80_m41 hn).1,Finset.sum_mul] at h₁
  refine le_trans (Finset.sum_le_sum ?_) (h₁.trans (L80_m49 hn hy))
  intro i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc i hi) (L80_m151 p hp _).1)
  rw [Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro j hj
  split
  · rw [L80_m207]
    refine (hu _ _).trans ?_
    split
    · exact (L80_m151 p hp _).1
    · exact le_rfl
  · exact le_of_not_gt (by assumption)
theorem L80_m231 {A : Fam n} {U i : Block n} (hA : ∀ e ∈ A, e.card = 2 → e ∈ pairs U)
    {V : Fam n} (hv : ∀ e ∈ V, e ∈ A → e ∈ pairs i) :
    pairs i ∩ A ⊆ pairs U ∧ V ∩ A ⊆ pairs (i ∩ U) := by
  have h₁ : pairs i ∩ A ⊆ pairs U := by
    intro e he
    obtain ⟨hi,ha⟩ := Finset.mem_inter.mp he
    exact hA e ha (Finset.mem_powersetCard.mp hi).2
  refine ⟨h₁,?_⟩
  rw [L80_m29]
  intro e he
  obtain ⟨hi,ha⟩ := Finset.mem_inter.mp he
  exact Finset.mem_inter.mpr ⟨hv e hi ha,h₁ (Finset.mem_inter.mpr ⟨hv e hi ha,ha⟩)⟩
theorem L80_m232 {U : Block n} {A V : Fam n} (hs : V ∩ A ⊆ pairs U)
    (hd : ¬Disjoint V A) :
    2 ≤ U.card ∧ ((V ∩ A).card ≠ 1 → 3 ≤ U.card) := by
  have hh : 0 < (V ∩ A).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
  have hl := Finset.card_le_card hs
  rw [pairs,Finset.card_powersetCard] at hl
  have h₂ : 2 ≤ U.card := Nat.le_of_not_gt fun h => by rw [Nat.choose_eq_zero_of_lt h] at hl; omega
  refine ⟨h₂,fun h => ?_⟩
  by_contra! h'
  rw [show U.card = 2 by omega,Nat.choose_self] at hl
  omega
theorem L80_m233 {U i : Block n} {t : ℕ} (hi : i.card = t)
    (hu : U.card ≤ t) (hne : i ≠ U) : (i ∩ U).card < t := by
  by_contra! he
  have h₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hi.le.trans he)
  have h₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hu.trans he)
  exact hne (h₁.symm.trans h₂)
theorem L80_m234 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (U : Block n) (hu : U.card ≤ b) (A : Fam n) (hA : ∀ e ∈ A, e.card = 2 → e ∈ pairs U)
    (H W C : Fam n) (hc : C ⊆ ordinary b H)
    (hw : ∀ i ∈ C, (pairs i ∩ W).card ≤ 1)
    (hd : ∀ i ∈ C, ¬Disjoint (free H i \ W) A) (he : ∀ i ∈ C, i ≠ U)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2) :
    (∑ i ∈ C, allOn p ((free H i \ W) \ A)) ≤ powN n (-53/100) := by
  have hs (i : Block n) := L80_m231 (i := i) (V := free H i \ W)
    hA (fun _ h' _ => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h').1).1)
  refine L80_m204 hn h hy U hu H W C hc hw (j := 2) (by norm_num)
    (fun i hi => ⟨(L80_m232 (hs i).2 (hd i hi)).1,
      L80_m233 (L80_m166 hn h H i (hc hi)).1 hu (he i hi)⟩)
    A (fun i _ => (hs i).1) p hp (by norm_num) (by norm_num)
theorem L80_m235 (hn : cutoff ≤ n) (h : Dense n b y) (hM : 85*n ≤ 100*M) (hm : M ≤ n)
    (U : Block n) (hu : U.card ≤ b) (A : Fam n) (hA : ∀ e ∈ A, e.card = 2 → e ∈ pairs U)
    (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (W C : Fam n) (hc : C ⊆ R.powersetCard (b-1) ∪ T.powersetCard (b-1))
    (hw : ∀ i ∈ C, (pairs i ∩ W).card ≤ 1 ∨ pairs i ⊆ W)
    (hd : ∀ i ∈ C, ¬Disjoint (insert i (pairs i \ W)) A) (hi : ∀ i ∈ C, i ∉ A)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ powN n (-817/1000)) (hv : q*nu M (b-1) ≤ n)
    (ht' : ∀ i ∈ C, p i ≤ 2*q) {a : ℝ} (ha : -17/10 ≤ a)
    (he : ∀ i ∈ C, -81/100 ≤ a ∨
      (U.card = b-1 ∧ i ≠ U ∧ (insert i (pairs i \ W) ∩ A).card ≠ 1)) :
    (∑ i ∈ C, allOn p (insert i (pairs i \ W) \ A)) ≤ powN n a := by
  have hs (i) (h' : i ∈ C) := L80_m231 (i := i) (V := insert i (pairs i \ W))
    hA (fun e he he' => (Finset.mem_sdiff.mp ((Finset.mem_insert.mp he).resolve_left
      (fun eq => hi i h' (eq ▸ he')))).1)
  have hl (i) (h' : i ∈ C) := L80_m232 (hs i h').2 (hd i h')
  have hw' (i) (h' : i ∈ C) : (pairs i ∩ W).card ≤ 1 := by
    refine (hw i h').resolve_right ?_
    intro hs
    apply hd i h'
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hs]
    simpa using hi i h'
  by_cases hh : -81/100 ≤ a
  · exact L80_m206 hn h hM hm U hu R T hr ht W C hc hw' (j := 2) (by norm_num)
      (fun i h' => (hl i h').1) A (fun i h' => (hs i h').1) hi p hp hq hq' hv ht'
      (by norm_num; linarith only [hh]) (by linarith only [ha]) (fun _ _ _ => hh)
  refine L80_m206 hn h hM hm U hu R T hr ht W C hc hw' (j := 3) (by norm_num)
    (fun i h' => (hl i h').2 ((he i h').resolve_left hh).2.2) A (fun i h' => (hs i h').1)
    hi p hp hq hq' hv ht' (by norm_num; linarith only [ha]) (by linarith only [ha]) ?_
  intro i h' eq
  obtain ⟨hu',hne,_⟩ := (he i h').resolve_left hh
  have hh' : i.card = b-1 := by
    rcases Finset.mem_union.mp (hc h') with h₁|h₁ <;> exact (Finset.mem_powersetCard.mp h₁).2
  exact False.elim ((L80_m233 hh' hu'.le hne).ne eq)
theorem L80_m236 (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hu : U.card = b) (B : Fam n)
    (hp : ∀ e ∈ B, e.card = 2)
    (hΔ : ∀ v : Fin n, num B (fun e => v ∈ e) ≤ powN n (520/1000))
    (hB : (B.card:ℝ) ≤ powN n (1520/1000))
    (C : Fam n) (hc : C ⊆ (Finset.univ : Block n).powersetCard b)
    (hf : ∀ i ∈ C, ∃ e ∈ pairs U, e ∈ pairs i ∧ (pairs i ∩ B.erase e).Nonempty) :
    (C.card:ℝ) ≤ (n.choose b:ℝ)*powN n (-24/10) := by
  let R : Block n := Finset.univ
  let w := fun (e i : Block n) => if e ∈ pairs i then ((pairs i ∩ B.erase e).card:ℝ) else 0
  have hw (e i) : 0 ≤ w e i := by unfold w; split <;> positivity
  have h₀ : (C.card:ℝ) ≤ ∑ i ∈ R.powersetCard b, ∑ e ∈ pairs U, w e i := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hc
      (f := fun i => ∑ e ∈ pairs U, w e i) (fun i _ _ => Finset.sum_nonneg (fun e _ => hw e i)))
    rw [show (C.card:ℝ) = ∑ _i ∈ C, (1:ℝ) by simp]
    refine Finset.sum_le_sum ?_
    intro i hi
    obtain ⟨e,he,he',hne⟩ := hf i hi
    refine le_trans ?_ (Finset.single_le_sum (fun e _ => hw e i) he)
    rw [show w e i = ((pairs i ∩ B.erase e).card:ℝ) from if_pos he']
    exact_mod_cast (show 1 ≤ (pairs i ∩ B.erase e).card from Finset.card_pos.mpr hne)
  have hb : ((pairs U).card:ℝ) ≤ powN n (1/1000) := by
    rw [pairs,Finset.card_powersetCard,hu,Nat.cast_choose_two]
    have hh := (L80_m46 hn h).2.1
    have hl : 0 ≤ L n := by linarith only [(L80_m41 hn).2.1]
    linarith only [(L80_m41 hn).2.2,mul_le_mul hh hh (Nat.cast_nonneg _) (by positivity),
      Nat.cast_nonneg (α := ℝ) b,sq_nonneg (L n)]
  rw [Finset.sum_comm] at h₀
  have hn' := (L80_m41 hn).1
  let a := (n.choose b:ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  refine h₀.trans (le_trans (b := ((pairs U).card:ℝ)*(a*powN n (-245/100))) ?_ ?_)
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro e he
    have h₁ := L80_m118 R b B hp e (Finset.mem_powersetCard.mp he).2 _ hΔ
    rw [show R.card = n by simp [R]] at h₁
    have h₂ := L80_m125 hn h (M := n) (by omega) le_rfl ((L80_m45 hn h).1.trans (Nat.sub_le _ _))
      (z := -246/100) (b' := 520/1000) hB (by norm_num) (by norm_num)
    refine (h₁.trans h₂).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (L80_m50 hn (by norm_num) (by norm_num)) ha
  · refine (mul_le_mul_of_nonneg_right hb (by unfold powN; positivity :
      0 ≤ a*powN n (-245/100))).trans ?_
    rw [mul_left_comm,L80_m43 hn']
    exact mul_le_mul_of_nonneg_left (L80_m49 hn (by norm_num)) ha
theorem L80_m237 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (U : Block n) (hu : U.card = b) (H W C : Fam n)
    (hp : ∀ e ∈ W ∪ inside H, e.card = 2)
    (hΔ : ∀ v : Fin n, num (W ∪ inside H) (fun e => v ∈ e) ≤ powN n (520/1000))
    (hB : ((W ∪ inside H).card:ℝ) ≤ powN n (1520/1000))
    (hc : C ⊆ ordinary b H) (hw : ∀ i ∈ C, (pairs i ∩ W).card = 1)
    (hd : ∀ i ∈ C, ¬Disjoint (free H i \ W) (free H U)) (he : ∀ i ∈ C, i ≠ U)
    (p : Block n → ℝ) (hp' : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2) :
    (∑ i ∈ C, allOn p ((free H i \ W) \ free H U)) ≤ powN n (-8/10) := by
  let S := C.filter fun i => 3 ≤ (i ∩ U).card
  have hs : S ⊆ C := Finset.filter_subset _ _
  have hh (i : Block n) : pairs i ∩ free H U ⊆ pairs U :=
    fun _ h' => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).1
  have ht := L80_m204 hn h hy U hu.le H W S (hs.trans hc) (fun i hi => (hw i (hs hi)).le)
    (j := 3) (by norm_num) (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
      L80_m233 (L80_m166 hn h H i (hc (hs hi))).1 hu.le (he i (hs hi))⟩)
    (free H U) (fun i _ => hh i) p hp' (a := -9/10) (by norm_num) (by norm_num)
  have h₀ : ((C \ S).card:ℝ) ≤ (n.choose b:ℝ)*powN n (-24/10) := by
    refine L80_m236 hn h U hu _ hp hΔ hB _ (fun _ hi =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hc (Finset.mem_sdiff.mp hi).1)).1).1) ?_
    intro i hi
    have h' := (Finset.mem_sdiff.mp hi).1
    obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hd i h')
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (pairs i ∩ W).card by rw [hw i h']; norm_num)
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hf,hf'⟩ := Finset.mem_inter.mp hf
    exact ⟨e,(Finset.mem_sdiff.mp he').1,(Finset.mem_sdiff.mp ha).1,f,Finset.mem_inter.mpr
      ⟨hf,Finset.mem_erase.mpr ⟨fun h => hb (h ▸ hf'),Finset.mem_union.mpr (.inl hf')⟩⟩⟩
  have h₁ : (∑ i ∈ C \ S, allOn p ((free H i \ W) \ free H U)) ≤
      ((C \ S).card:ℝ)*(8*(2:ℝ)^(-d b)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro i hi
    obtain ⟨hi',hi''⟩ := Finset.mem_sdiff.mp hi
    have hl : (i ∩ U).card ≤ 2 := by
      by_contra! h'
      exact hi'' (Finset.mem_filter.mpr ⟨hi',h'⟩)
    have ha : ((free H i \ W) ∩ free H U).card ≤ 1 := by
      have h' := (L80_m231 (i := i) (U := U) (A := free H U) (V := free H i \ W)
        (fun _ h _ => (Finset.mem_sdiff.mp h).1)
        (fun _ h _ => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1)).2
      refine (Finset.card_le_card h').trans ?_
      rw [pairs,Finset.card_powersetCard]
      exact (Nat.choose_le_choose 2 hl).trans (by decide)
    have hb : (free H i ∩ W).card ≤ 1 := (Finset.card_le_card (show free H i ∩ W ⊆ pairs i ∩ W
      from Finset.inter_subset_inter Finset.sdiff_subset (Finset.Subset.refl _))).trans (hw i hi').le
    have h₂ : (free H i).card ≤ ((free H i \ W) \ free H U).card+2 := by
      have h₁ := Finset.card_sdiff_add_card_inter (free H i) W
      have h₂ := Finset.card_sdiff_add_card_inter (free H i \ W) (free H U)
      omega
    have h₃ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₂
    rw [pow_add] at h₃
    refine (L80_m151 p hp' _).2.1.trans (le_trans (b := 4*fair (free H i)) ?_ ?_)
    · unfold fair pwr
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h₃]
    · linarith only [(L80_m166 hn h H i (hc hi')).2.2.2.1]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right h₀ (by positivity))
  rw [show ∀ a t z : ℝ, a*t*(8*z) = 8*(a*z*t) by intros; ring,← nu,h.2.1,
    L80_m43 (L80_m41 hn).1] at h₂
  rw [← Finset.sum_sdiff hs]
  have h₃ := L80_m49 hn (show 1+y+-24/10 ≤ -9/10 by linarith only [hy])
  linarith only [ht,h₂,h₃,L80_m50 hn (a := 9) (x := -9/10) (y := -8/10)
    (by norm_num) (by norm_num)]
theorem L80_m238 {P : Fam n} (hp : disj P) (e : Block n) (he : e.card = 2)
    (T : Finset (Block n × Fin n))
    (h : ∀ x ∈ T, x.1 ∈ P ∧ e ∈ star x.1 x.2) :
    T.card ≤ 4 := by
  let S := fun a : Fin n => P.filter fun i => a ∈ i
  have hs (a) : (S a).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    by_contra h'
    exact Finset.disjoint_left.mp (hp hi hj h') hi' hj'
  have ht : T ⊆ (e.biUnion S) ×ˢ e := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := h x hx
    obtain ⟨hv,u,hu,hu'⟩ := L80_m176 h₂
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨u,hu',Finset.mem_filter.mpr ⟨h₁,hu⟩⟩,hv⟩
  have h₁ : (e.biUnion S).card ≤ 2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun a _ => hs a)).trans ?_)
    simp [he]
  exact (Finset.card_le_card ht).trans (by rw [Finset.card_product,he]; omega)
theorem L80_m239 (P Q : Fam n) (hp : disj P) (hq : disj Q)
    (A : Fam n) (T : Finset (Block n × Fin n))
    (h : ∀ x ∈ T, x.1 ∈ P ∪ Q ∧ ¬Disjoint (star x.1 x.2) A) :
    T.card ≤ A.card*8 := by
  let S := fun e => T.filter fun x => e ∈ star x.1 x.2
  have ht : T ⊆ A.biUnion S := by
    intro x hx
    obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (h x hx).2
    exact Finset.mem_biUnion.mpr ⟨e,he',Finset.mem_filter.mpr ⟨hx,he⟩⟩
  refine (Finset.card_le_card ht).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ => 8) ?_).trans (by simp)))
  intro e he
  by_cases hs : (S e).Nonempty
  · obtain ⟨x,hx⟩ := hs
    have he' := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).1).2
    let U := (S e).filter fun x => x.1 ∈ P
    have hu : U ⊆ S e := Finset.filter_subset _ _
    have h₁ := L80_m238 hp e he' U (fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp (hu hi)).2⟩)
    have h₂ := L80_m238 hq e he' (S e \ U) (by
      intro i hi
      obtain ⟨hi',hi''⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi'
      exact ⟨(Finset.mem_union.mp (h i h₁).1).resolve_left
        (fun h' => hi'' (Finset.mem_filter.mpr ⟨hi',h'⟩)),h₂⟩)
    rw [Finset.card_sdiff_of_subset hu] at h₂
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
theorem L80_m240 {U V : Block n} {v w : Fin n} (hv : v ∉ U)
    (hc : 4 ≤ U.card) (h : U = V → v ≠ w)
    (hi : U ≠ V → 4*(U ∩ V).card ≤ 3*U.card) :
    4*(star U v ∩ star V w).card ≤ 3*U.card := by
  by_cases he : v = w
  · subst w
    have hh : star U v ∩ star V v ⊆ star (U ∩ V) v := by
      intro e he
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨h₃,_⟩ := Finset.mem_sdiff.mp hb
      have h₄ := Finset.mem_inter.mpr ⟨h₁,h₃⟩
      have heq : insert v U ∩ insert v V = insert v (U ∩ V) := by
        ext; simp only [Finset.mem_insert,Finset.mem_inter]; tauto
      rw [← L80_m29,heq] at h₄
      exact Finset.mem_sdiff.mpr ⟨h₄,fun h' => h₂ (Finset.powersetCard_mono
        (show U ∩ V ⊆ U from Finset.inter_subset_left) h')⟩
    have hh' := Finset.card_le_card hh
    rw [L80_m175 (fun h => hv (Finset.mem_inter.mp h).1)] at hh'
    have h₅ := hi (fun eq => h eq rfl)
    omega
  · have hh : star U v ∩ star V w ⊆ ({({v,w} : Block n)} : Fam n) := by
      intro e he'
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he'
      have hs : ({v,w} : Block n) ⊆ e := Finset.insert_subset (L80_m176 ha).1
        (Finset.singleton_subset_iff.mpr (L80_m176 hb).1)
      apply Finset.mem_singleton.mpr
      exact (Finset.eq_of_subset_of_card_le hs (by
        rw [(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ha).1).2]; simp [he])).symm
    have h' := Finset.card_le_card hh
    rw [Finset.card_singleton] at h'
    omega
theorem L80_m241 (hn : cutoff ≤ n) (h : Dense n b y) (t : ℕ) (ht : b-1 ≤ 4*t) :
    1/pwr t ≤ powN n (-4/10) := by
  obtain ⟨hn',_,_⟩ := L80_m41 hn
  have hi := (L80_m49 hn (show (4:ℝ)/10 + 4/10 + (4/10+4/10) ≤ 1998/1000 by norm_num)).trans
    ((L80_m46 hn h).2.2.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht))
  rw [← L80_m43 hn',← L80_m43 hn',Nat.mul_comm,pow_mul] at hi
  have h₁ : powN n (4/10) ≤ pwr t := by
    by_contra! hl
    have hh := pow_lt_pow_left₀ hl (show 0 ≤ pwr t by unfold pwr; positivity) (by decide : 4 ≠ 0)
    exact hh.not_ge (by rw [show powN n (4/10)^4 = powN n (4/10)*powN n (4/10)*
      (powN n (4/10)*powN n (4/10)) by ring]; exact hi)
  rw [show (-4:ℝ)/10 = -(4/10) by ring,powN,Real.rpow_neg (Nat.cast_nonneg _)]
  exact one_div_le_one_div_of_le (by unfold powN; positivity : 0 < powN n (4/10)) h₁ |>.trans
    (le_of_eq (by rw [one_div,powN]))
theorem L80_m242 (hn : cutoff ≤ n) (h : Dense n b y) (P Q : Fam n)
    (hp : disj P) (hq : disj Q)
    (T : Finset (Block n × Fin n))
    (ht : ∀ x ∈ T, x.1 ∈ P ∪ Q ∧ x.1.card = b-1 ∧ x.2 ∉ x.1)
    (ho : ∀ x ∈ T, ∀ y ∈ T, x.1 ≠ y.1 → 4*(x.1 ∩ y.1).card ≤ 3*(b-1))
    (p : Block n → ℝ) (ha : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (x : Block n × Fin n) (hx : x ∈ T) (V : Finset (Block n × Fin n))
    (hv : V ⊆ T.erase x) (hd : ∀ y ∈ V, ¬Disjoint (star y.1 y.2) (star x.1 x.2)) :
    (∑ y ∈ V, allOn p (star y.1 y.2 \ star x.1 x.2)) ≤ powN n (-3/10) := by
  have hs (y) (hy : y ∈ V) := (Finset.mem_erase.mp (hv hy)).2
  have hc := L80_m239 P Q hp hq _ V (fun y hy => ⟨(ht y (hs y hy)).1,hd y hy⟩)
  rw [L80_m175 (ht x hx).2.2,(ht x hx).2.1] at hc
  have hh : (V.card:ℝ) ≤ powN n (2/1000) := by
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr (hc.trans (Nat.mul_le_mul_right _ (Nat.sub_le b 1)))
    rw [Nat.cast_mul,Nat.cast_ofNat] at h₁
    linarith only [h₁,(L80_m123 hn h).1,Nat.cast_nonneg (α := ℝ) b,
      L80_m50 hn (x := 1/1000) (y := 2/1000) (a := 8) (by norm_num) (by norm_num)]
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ powN n (-4/10) by unfold powN; positivity)
  rw [L80_m43 (L80_m41 hn).1,← nsmul_eq_mul,← Finset.sum_const] at he
  refine le_trans (Finset.sum_le_sum ?_) (he.trans (L80_m49 hn (by norm_num)))
  intro y hy
  have ht' := ht y (hs y hy)
  have hh' := L80_m240 (V := x.1) (w := x.2) ht'.2.2
    (ht'.2.1.symm ▸ (L80_m122 hn h).1)
    (fun h₁ h₂ => (Finset.mem_erase.mp (hv hy)).1 (Prod.ext h₁ h₂))
    (fun h₁ => by rw [ht'.2.1]; exact ho y (hs y hy) x hx h₁)
  have h₁ := Finset.card_sdiff_add_card_inter (star y.1 y.2) (star x.1 x.2)
  rw [L80_m175 ht'.2.2] at h₁
  refine (L80_m151 p ha _).2.1.trans (L80_m241 hn h _ ?_)
  have := ht'.2.1
  omega
theorem L80_m243 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (P Q : Fam n) (R T : Block n)
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r) :
    let c := b-1
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let keep := fun (R : Block n) (P Q : Fam n) => (clean c H R ∩ P).filter fun U =>
      ∀ V ∈ Q, 4*(U ∩ V).card ≤ 3*c
    let L := keep R P Q
    let L' := keep T Q P
    let Z := fun U => (Finset.univ : Block n).filter fun v =>
      v ∉ U ∧ Disjoint (star U v) (W ∪ inside H)
    ∃ F : Finset (Block n × Fin n),
      (∀ x ∈ F, ∀ Z : Fam n, (∀ V ∈ tests b H, ¬free H V ⊆ Z ∪ W) → ¬star x.1 x.2 ⊆ Z) ∧
      (∀ a : Fam n → ℝ, (∑ x ∈ F, a (star x.1 x.2)) =
        (∑ i ∈ L, ∑ v ∈ Z i, a (star i v)) + ∑ i ∈ L', ∑ v ∈ Z i, a (star i v)) ∧
      (F.card:ℝ) ≤ 2*(n:ℝ)*n ∧ F ⊆ stars c H P ∪ stars c H Q ∧
      (∀ x ∈ F, x.1 ∈ P ∪ Q ∧ x.1.card = c ∧ x.2 ∉ x.1) ∧
      (∀ x ∈ F, ∀ z ∈ F, x.1 ≠ z.1 → 4*(x.1 ∩ z.1).card ≤ 3*c) ∧
      (∀ x ∈ F, 1 < (pairs (insert x.2 x.1) ∩ W).card) := by
  intro c W keep L L' Z
  let F := ((L ∪ L') ×ˢ (Finset.univ : Block n)).filter fun x => x.2 ∈ Z x.1
  have hl : L ⊆ clean c H R ∩ P := Finset.filter_subset _ _
  have hl' : L' ⊆ clean c H T ∩ Q := Finset.filter_subset _ _
  have hc : 4 ≤ c := (L80_m122 hn h).1
  have hd : Disjoint L L' := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have ht := (Finset.mem_filter.mp hi).2 i (Finset.mem_inter.mp (hl' hj)).2
    have he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (hl hi)).1).1).2
    rw [Finset.inter_self,he] at ht
    omega
  have hf (x : Block n × Fin n) (hx : x ∈ F) :
      (x.1 ∈ L ∪ L') ∧ x.2 ∉ x.1 ∧ Disjoint (star x.1 x.2) (W ∪ inside H) :=
    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1,
     (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩
  have hg (x) (hx : x ∈ F) : x.1 ∈ (clean c H R ∪ clean c H T) ∩ (P ∪ Q) := by
    rcases Finset.mem_union.mp (hf x hx).1 with h₁|h₁
    · obtain ⟨h₂,h₃⟩ := Finset.mem_inter.mp (hl h₁)
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inl h₂),Finset.mem_union.mpr (.inl h₃)⟩
    · obtain ⟨h₂,h₃⟩ := Finset.mem_inter.mp (hl' h₁)
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inr h₂),Finset.mem_union.mpr (.inr h₃)⟩
  have he (x) (hx : x ∈ F) := (L80_m145 c H R T (Finset.mem_inter.mp (hg x hx)).1).1
  refine ⟨F,?_,?_,?_,?_,fun x hx => ⟨(Finset.mem_inter.mp (hg x hx)).2,he x hx,
    (hf x hx).2.1⟩,?_,?_⟩
  · intro x hx
    obtain ⟨hu,hv,hd⟩ := hf x hx
    refine (L80_m190 hn h H P Q R T x.1 ?_ x.2 hv hd).2
    exact Finset.union_subset_union hl hl' hu
  · intro a
    unfold F
    rw [Finset.sum_filter,Finset.sum_product,Finset.sum_union hd]
    simp only [Finset.sum_ite_mem,Finset.univ_inter]
  · have bounds {R₀ : Block n} {P₀ S : Fam n} (hsh : P₀ ∈ shapes R₀ K c r)
        (hs : S ⊆ clean c H R₀ ∩ P₀) : (S.card:ℝ) ≤ n :=
      (Nat.cast_le.mpr (L80_m191 (by omega) hsh S (fun i hi => ⟨(Finset.mem_inter.mp (hs hi)).2,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (hs hi)).1).1).2⟩))).trans
        (L80_m48 hn h u).1
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card (show
      F ⊆ (L ∪ L') ×ˢ (Finset.univ : Block n) from Finset.filter_subset _ _))
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint hd,
      Nat.cast_mul,Nat.cast_add] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [bounds hp hl,bounds hq hl']) (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hf x hx
    rcases Finset.mem_union.mp h₁ with h₁|h₁
    · exact Finset.mem_union.mpr (.inl (L80_m186 c (by omega) H P Q R _ (hl h₁) _ h₂ h₃).1)
    · unfold W at h₃
      rw [Finset.union_comm (inside P \ inside H)] at h₃
      exact Finset.mem_union.mpr (.inr (L80_m186 c (by omega) H Q P T _ (hl' h₁) _ h₂ h₃).1)
  · intro x hx z hz hn
    rcases Finset.mem_union.mp (hf x hx).1 with h₁|h₁ <;>
      rcases Finset.mem_union.mp (hf z hz).1 with h₂|h₂
    · rw [Finset.disjoint_iff_inter_eq_empty.mp ((L80_m17 hp).1
        (Finset.mem_inter.mp (hl h₁)).2 (Finset.mem_inter.mp (hl h₂)).2 hn)]; simp
    · exact (Finset.mem_filter.mp h₁).2 _ (Finset.mem_inter.mp (hl' h₂)).2
    · exact (Finset.mem_filter.mp h₁).2 _ (Finset.mem_inter.mp (hl h₂)).2
    · rw [Finset.disjoint_iff_inter_eq_empty.mp ((L80_m17 hq).1
        (Finset.mem_inter.mp (hl' h₁)).2 (Finset.mem_inter.mp (hl' h₂)).2 hn)]; simp
  · intro x hx
    by_contra! h'
    have hs : pairs x.1 ⊆ pairs (insert x.2 x.1) ∩ W := Finset.subset_inter
      (Finset.powersetCard_mono (Finset.subset_insert _ _)) ((L80_m146 c hc H P Q R T).1 _ (hg x hx))
    have h₂ := Finset.card_le_card hs
    rw [pairs,Finset.card_powersetCard,he x hx] at h₂
    exact absurd ((Nat.choose_le_choose 2 hc).trans (h₂.trans h')) (by decide)
theorem L80_m244 (hn : cutoff ≤ n) (h : Dense n b y)
    (T : Finset (Block n × Fin n)) (ht : (T.card:ℝ) ≤ 2*(n:ℝ)*n)
    (he : ∀ x ∈ T, x.1.card = b-1 ∧ x.2 ∉ x.1)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2) :
    (∑ x ∈ T, allOn p (star x.1 x.2)) ≤ powN n (1/100) := by
  have h₁ := L80_m50 hn (a := 2) (x := 2) (y := 1/100 + 1998/1000) (by norm_num) (by norm_num)
  rw [← L80_m43 (L80_m41 hn).1,show powN n 2 = (n:ℝ)^2 from Real.rpow_two _] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (L80_m46 hn h).2.2
    (by unfold powN; positivity : 0 ≤ powN n (1/100)))
  refine le_trans (b := (T.card:ℝ)*(1/pwr (b-1))) ?_ ?_
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => (L80_m151 p hp _).2.1.trans ?_
    rw [fair,L80_m175 (he x hx).2,(he x hx).1]
  · rw [← mul_div_assoc,div_le_iff₀ (by unfold pwr; positivity)]
    linarith only [ht,h₂]
theorem L80_m245 (hn : cutoff ≤ n) (P Q : Fam n)
    (ha : admB b H P) (hb : admB b H Q) (T : Finset (Block n × Fin n))
    (ht : T ⊆ stars (b-1) H P ∪ stars (b-1) H Q)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (F : Fam n → Fam n → ℝ)
    (hu : ∀ X Y, F X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y)) :
    (∑ x ∈ T, ∑ j ∈ exceptional b H, F (star x.1 x.2) (free H j)) ≤ powN n (-2/100) := by
  let a := fun x : Block n × Fin n => ∑ j ∈ exceptional b H with ¬Disjoint (free H j)
    (star x.1 x.2), fair (free H j ∪ star x.1 x.2)
  have h₀ (x) : 0 ≤ a x := Finset.sum_nonneg fun _ _ => by unfold fair pwr; positivity
  have h₁ : (∑ x ∈ T, ∑ j ∈ exceptional b H, F (star x.1 x.2) (free H j)) ≤ ∑ x ∈ T, a x := by
    refine Finset.sum_le_sum ?_
    intro x _
    unfold a
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => (hu _ _).trans ?_
    by_cases hd : Disjoint (free H j) (star x.1 x.2)
    · simp [hd]
    · simp only [hd,if_false,not_false_eq_true,if_true,Finset.union_comm (free H j)]
      exact (L80_m151 p hp _).2.1
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg ht (f := a) (fun x _ _ => h₀ x)
  have h₃ := Finset.sum_union_inter (s₁ := stars (b-1) H P) (s₂ := stars (b-1) H Q) (f := a)
  have h₄ : 0 ≤ ∑ x ∈ stars (b-1) H P ∩ stars (b-1) H Q, a x :=
    Finset.sum_nonneg fun x _ => h₀ x
  have h₅ : (∑ x ∈ stars (b-1) H P, a x) ≤ powN n (-1/10) := ha.2.2.2
  have h₆ : (∑ x ∈ stars (b-1) H Q, a x) ≤ powN n (-1/10) := hb.2.2.2
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,L80_m50 hn (a := 2) (x := -1/10) (y := -2/100)
    (by norm_num) (by norm_num)]
theorem L80_m246 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (H W : Fam n) (hd : Disjoint W (inside H))
    (hw : (W.card:ℝ) ≤ powN n (1001/1000)) (hs : W ⊆ free H Finset.univ)
    (p : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2) :
    (∑ U ∈ ordinary b H with (pairs U ∩ W).card = 1, allOn p (free H U \ W)) ≤ powN n (47/100) := by
  have h₀ := (L80_m172 hn h H W hs).1
  rw [L80_m168 b H W hd] at h₀
  have h₁ : 2*((W.card:ℝ)*(2*theta n b)) ≤ powN n (47/100) := by
    obtain ⟨ht,ht'⟩ := L80_m165 hn h hy
    have h₂ := mul_le_mul hw ht' ht (by unfold powN; positivity)
    rw [L80_m43 (L80_m41 hn).1] at h₂
    have h₃ := L80_m50 hn (a := 4) (x := 1001/1000 + -539/1000) (y := 47/100)
      (by norm_num) (by norm_num)
    linarith only [h₂,h₃]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)).trans h₁)
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro U _
  split
  · rename_i hm
    have he : free H U ∩ W = pairs U ∩ W := by
      ext e
      simp only [Finset.mem_inter,free,Finset.mem_sdiff]
      exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' =>
        ⟨⟨h'.1,Finset.disjoint_left.mp hd h'.2⟩,h'.2⟩⟩
    have h' : (free H U ∩ W).card = 1 := by rw [he,hm]
    rw [hm,Nat.cast_one,one_mul,← L80_m169 _ _ h']
    exact (L80_m151 p hp _).2.1
  · unfold fair pwr
    positivity
theorem L80_m247 (hn : cutoff ≤ n) (h : Dense n b y)
    (hM : 85*n ≤ 100*M) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (W D : Fam n) (hw : (W.card:ℝ) ≤ powN n (1001/1000)) (he : ∀ e ∈ W, e.card = 2)
    (hd : D ⊆ R.powersetCard (b-1) ∪ T.powersetCard (b-1))
    (hm : ∀ i ∈ D, (pairs i ∩ W).card = 1)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hv : q*nu M (b-1) ≤ n)
    (ht' : ∀ i ∈ D, p i ≤ 2*q) :
    (∑ i ∈ D, allOn p (insert i (pairs i \ W))) ≤ powN n (1/100) := by
  let c := b-1
  let a := (2:ℝ)^(-d c)
  have ha : 0 ≤ a := by unfold a; positivity
  let m := fun i => ((pairs i ∩ W).card:ℝ)
  have h₀ (V : Block n) (hV : V.card = M) :
      (∑ i ∈ V.powersetCard c, m i) ≤ (M.choose c:ℝ)*powN n (-997/1000) := by
    have hh := L80_m131 hn h (R := V) (by rwa [hV]) W he hw
    rw [Finset.card_powersetCard,hV] at hh
    exact hh
  have h₁ : (D.card:ℝ) ≤ 2*((M.choose c:ℝ)*powN n (-997/1000)) := by
    have hh : (D.card:ℝ) = ∑ i ∈ D, m i := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by simp [m,hm i hi])]
      simp
    have h₂ (i) : 0 ≤ m i := Nat.cast_nonneg _
    have h₃ := Finset.sum_le_sum_of_subset_of_nonneg hd (f := m) (fun i _ _ => h₂ i)
    have h₄ := Finset.sum_union_inter (s₁ := R.powersetCard c) (s₂ := T.powersetCard c) (f := m)
    have h₅ := Finset.sum_nonneg (s := R.powersetCard c ∩ T.powersetCard c)
      (f := m) (fun i _ => h₂ i)
    rw [hh]
    linarith only [h₃,h₄,h₅,h₀ R hr,h₀ T ht]
  refine le_trans (b := (D.card:ℝ)*(2*q*(2*a))) ?_ ?_
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro i hi
    have hc : i.card = c := by
      rcases Finset.mem_union.mp (hd hi) with h' | h' <;>
        exact (Finset.mem_powersetCard.mp h').2
    have h₄ : i ∉ pairs i \ W := fun h' => L80_m86 hn h
      (hc.symm.trans (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h').1).2)
    rw [show allOn p (insert i (pairs i \ W)) = p i * allOn p (pairs i \ W) from Finset.prod_insert h₄]
    have h₅ := L80_m151 p hp (pairs i \ W)
    exact mul_le_mul (ht' i hi) (h₅.2.1.trans (L80_m192 c i hc W (hm i hi).le))
      h₅.1 (by positivity)
  · have h₂ : q*((M.choose c:ℝ)*a) ≤ n := hv
    have h₃ := L80_m50 hn (a := 8) (x := 1+ -997/1000) (y := 1/100) (by norm_num) (by norm_num)
    rw [← L80_m43 (L80_m41 hn).1,show powN n 1 = n from Real.rpow_one _] at h₃
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*q*(2*a) by positivity),h₃,
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ powN n (-997/1000) by unfold powN; positivity)]
theorem L80_m248 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (P Q : Fam n) (R T : Block n)
    (hr : R.card = M) (ht : T.card = M)
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (p : Block n → ℝ) (ha : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2) :
    let c := b-1
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let S := clean c H R ∪ clean c H T
    let q := (r c:ℝ)/nu M c
    let A := (S ∩ (P ∪ Q)) ∪ S.filter (fun i => (pairs i ∩ W).card ≤ 1)
    let D := A.filter fun i => (pairs i ∩ W).card ≠ 0
    (∀ i ∈ S, p i ≤ 2*q) →
      (∑ i ∈ D, allOn p (insert i (pairs i \ W))) ≤ powN n (2/10) := by
  intro c W S q A D ht'
  have hc := (L80_m122 hn h).1
  let B := S ∩ (P ∪ Q)
  have h₁ {R₀ : Block n} {P₀ : Fam n} (hP : P₀ ∈ shapes R₀ K c r) :
      ((S ∩ P₀).card:ℝ) ≤ (n:ℝ) := by
    refine (Nat.cast_le.mpr (L80_m191 (L80_m46 hn h).1 hP _ ?_)).trans (L80_m48 hn h u).1
    intro i hi
    exact ⟨(Finset.mem_inter.mp hi).2,(L80_m145 c H R T (Finset.mem_inter.mp hi).1).1⟩
  have hb : (B.card:ℝ) ≤ 2*(n:ℝ) := by
    have hs : B ⊆ (S ∩ P) ∪ (S ∩ Q) := by
      intro e he; simp only [B,Finset.mem_inter,Finset.mem_union] at he ⊢; tauto
    have h₂ := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
    rw [Nat.cast_add] at h₂
    linarith only [h₁ hp,h₁ hq,h₂]
  have hq₀ : 0 ≤ q := (L80_m65 hn h hm u).2.1
  have h₂ : (∑ i ∈ D ∩ B, allOn p (insert i (pairs i \ W))) ≤ powN n (19/100) := by
    refine le_trans (b := ((D ∩ B).card:ℝ)*(2*q)) ?_ ?_
    · rw [← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_le_sum ?_
      intro i hi
      have h' := (Finset.mem_inter.mp hi).2
      rw [Finset.sdiff_eq_empty_iff_subset.mpr ((L80_m146 c hc H P Q R T).1 i h')]
      simpa [allOn] using ht' i (Finset.mem_inter.mp h').1
    · have h₃ := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card
        (show D ∩ B ⊆ B from Finset.inter_subset_right))).trans hb
      have h₄ := L80_m50 hn (a := 4) (x := 1 + -817/1000) (y := 19/100)
        (by norm_num) (by norm_num)
      rw [← L80_m43 (L80_m41 hn).1,show powN n 1 = n from Real.rpow_one _] at h₄
      have h₅ : q ≤ powN n (-817/1000) := (L80_m65 hn h hm u).2.2.1
      linarith only [h₄,mul_le_mul h₃ h₅ hq₀ (by positivity)]
  have h₃ (i) (hi : i ∈ D \ (D ∩ B)) : i ∈ S ∧ (pairs i ∩ W).card = 1 := by
    obtain ⟨hi,hh⟩ := Finset.mem_sdiff.mp hi
    have h' := (Finset.mem_union.mp (Finset.mem_filter.mp hi).1).resolve_left
      (fun h' => hh (Finset.mem_inter.mpr ⟨hi,h'⟩))
    obtain ⟨hi',hl⟩ := Finset.mem_filter.mp h'
    exact ⟨hi',by have := (Finset.mem_filter.mp hi).2; omega⟩
  obtain ⟨_,hpair,hw,_⟩ := L80_m130 hn h u hp hq
  have hM := u.params.1
  have h₄ := L80_m247 hn h hM R T hr ht W (D \ (D ∩ B)) hw
    (fun e he => hpair e (Finset.mem_union.mpr (.inl he))) (fun i hi =>
      Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _) (h₃ i hi).1)
    (fun i hi => (h₃ i hi).2) p ha hq₀
    ((L80_m65 hn h hm u).2.2.2.1.le.trans (L80_m48 hn h u).1)
    (fun i hi => ht' i (h₃ i hi).1)
  rw [← Finset.sum_sdiff (show D ∩ B ⊆ D from Finset.inter_subset_left)]
  linarith only [h₂,h₄,L80_m49 hn (show (1:ℝ)/100 ≤ 19/100 by norm_num),
    L80_m50 hn (x := 19/100) (y := 2/10) (a := 2) (by norm_num) (by norm_num)]
theorem L80_m249 (p : Block n → ℝ) (F : Fam n → Fam n → ℝ)
    (hu : ∀ X Y, F X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y)) :
    (∀ X Y, 0 < F X Y → ¬Disjoint Y X) ∧
    (∀ X Y, F Y X ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y)) := by
  constructor
  · intro X Y h hd
    have h' := hu X Y
    rw [if_pos hd] at h'
    exact h.not_ge h'
  · intro X Y
    simpa only [disjoint_comm (a := X),Finset.union_comm Y X] using hu Y X
theorem L80_m250 {α : Type} (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (S : Finset α) (f : α → Fam n) (U : α → Block n)
    (hs : ∀ i ∈ S, (U i).card ≤ b) (hf : ∀ i ∈ S, ∀ e ∈ f i, e.card = 2 → e ∈ pairs (U i))
    {x : ℝ} (hx : (∑ i ∈ S, allOn p (f i)) ≤ powN n x) (ha : x ≤ 51/100)
    (F : Fam n → Fam n → ℝ)
    (hu : ∀ X Y, F X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y))
    (V : α → Fam n) (H W : Fam n)
    (hc : ∀ i ∈ S, V i ⊆ ordinary b H) (hw : ∀ i ∈ S, ∀ j ∈ V i, (pairs j ∩ W).card ≤ 1)
    (he : ∀ i ∈ S, ∀ j ∈ V i, j ≠ U i) :
    (∑ i ∈ S, ∑ j ∈ V i, F (f i) (free H j \ W)) ≤ powN n (-2/100) := by
  refine L80_m230 hn p hp S V f (fun j => free H j \ W) F hu hx (y := -53/100)
    (by linarith only [ha]) ?_
  intro i hi
  exact L80_m234 hn h hy _ (hs i hi) _ (hf i hi) H W _ ((Finset.filter_subset _ _).trans (hc i hi))
    (fun j hj => hw i hi j (Finset.mem_filter.mp hj).1)
    (fun j hj => (L80_m249 p F hu).1 _ _ (Finset.mem_filter.mp hj).2)
    (fun j hj => he i hi j (Finset.mem_filter.mp hj).1) p hp
theorem L80_m251 {α : Type} (hn : cutoff ≤ n) (h : Dense n b y)
    (hM : 85*n ≤ 100*M) (hm : M ≤ n) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (W A : Fam n) (hc : A ⊆ R.powersetCard (b-1) ∪ T.powersetCard (b-1))
    (hw : ∀ i ∈ A, (pairs i ∩ W).card ≤ 1 ∨ pairs i ⊆ W)
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ powN n (-817/1000)) (hv : q*nu M (b-1) ≤ n)
    (ht' : ∀ i ∈ A, p i ≤ 2*q)
    (S : Finset α) (f : α → Fam n) (U : α → Block n)
    (hs : ∀ i ∈ S, (U i).card ≤ b) (hf : ∀ i ∈ S, ∀ e ∈ f i, e.card = 2 → e ∈ pairs (U i))
    {x : ℝ} (hx : (∑ i ∈ S, allOn p (f i)) ≤ powN n x)
    (F : Fam n → Fam n → ℝ)
    (hu : ∀ X Y, F X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y))
    (V : α → Fam n) (hd : ∀ i ∈ S, V i ⊆ A) (hi : ∀ i ∈ S, ∀ j ∈ V i, j ∉ f i)
    {a : ℝ} (ha : -17/10 ≤ a) (ha' : x+a ≤ -2/100)
    (he : -81/100 ≤ a ∨ ∀ i ∈ S, ∀ j ∈ V i, (U i).card = b-1 ∧ j ≠ U i ∧
      (0 < F (f i) (insert j (pairs j \ W)) → (insert j (pairs j \ W) ∩ f i).card ≠ 1)) :
    (∑ i ∈ S, ∑ j ∈ V i, F (f i) (insert j (pairs j \ W))) ≤ powN n (-2/100) := by
  refine L80_m230 hn p hp S V f (fun j => insert j (pairs j \ W)) F hu hx ha' ?_
  intro i hi'
  refine L80_m235 hn h hM hm _ (hs i hi') _ (hf i hi') R T hr ht W _
    ((Finset.filter_subset _ _).trans ((hd i hi').trans hc))
    (fun j hj => hw j (hd i hi' (Finset.mem_filter.mp hj).1))
    (fun j hj => (L80_m249 p F hu).1 _ _ (Finset.mem_filter.mp hj).2)
    (fun j hj => hi i hi' j (Finset.mem_filter.mp hj).1) p hp hq hq' hv
    (fun j hj => ht' j (hd i hi' (Finset.mem_filter.mp hj).1)) ha ?_
  intro j hj
  rcases he with he|he
  · exact .inl he
  · obtain ⟨h₁,h₂,h₃⟩ := he i hi' j (Finset.mem_filter.mp hj).1
    exact .inr ⟨h₁,h₂,h₃ (Finset.mem_filter.mp hj).2⟩
theorem L80_m252 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (hM : 85*n ≤ 100*M) (hm : M ≤ n) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (H W P Q : Fam n) (hp : disj P) (hq : disj Q) (ha : admB b H P) (hb : admB b H Q)
    (hpw : ∀ e ∈ W ∪ inside H, e.card = 2)
    (hΔ : ∀ v : Fin n, num (W ∪ inside H) (fun e => v ∈ e) ≤ powN n (520/1000))
    (hB : ((W ∪ inside H).card:ℝ) ≤ powN n (1520/1000))
    (A D I : Fam n) (hc : A ⊆ R.powersetCard (b-1) ∪ T.powersetCard (b-1))
    (hw : ∀ i ∈ A, (pairs i ∩ W).card ≤ 1 ∨ pairs i ⊆ W)
    (hD : D ⊆ A) (hI : I ⊆ A) (hDI : Disjoint D I)
    (p : Block n → ℝ) (hp' : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq' : q ≤ powN n (-817/1000)) (hv : q*nu M (b-1) ≤ n)
    (ht' : ∀ i ∈ A, p i ≤ 2*q)
    (Y : Finset (Block n × Fin n)) (hY : Y ⊆ stars (b-1) H P ∪ stars (b-1) H Q)
    (h₁ : ∀ x ∈ Y, x.1 ∈ P ∪ Q ∧ x.1.card = b-1 ∧ x.2 ∉ x.1)
    (h₂ : ∀ x ∈ Y, ∀ z ∈ Y, x.1 ≠ z.1 → 4*(x.1 ∩ z.1).card ≤ 3*(b-1))
    (h₃ : ∀ x ∈ Y, 1 < (pairs (insert x.2 x.1) ∩ W).card)
    :
    let O := (ordinary b H).filter fun i => (pairs i ∩ W).card = 0
    let C := (ordinary b H).filter fun i => (pairs i ∩ W).card = 1
    let X := exceptional b H
    let e := free H
    let f := fun i => free H i \ W
    let g := fun i => insert i (pairs i \ W)
    let t := fun x : Block n × Fin n => star x.1 x.2
    (∑ i ∈ X, allOn p (e i)) ≤ powN n (56/100) →
    (∑ i ∈ C, allOn p (f i)) ≤ powN n (47/100) →
    (∑ i ∈ Y, allOn p (t i)) ≤ powN n (1/100) →
    (∑ i ∈ D, allOn p (g i)) ≤ powN n (2/10) →
    (∑ i ∈ I, allOn p (g i)) ≤ powN n (101/100) →
    (∀ i ∈ I, (∑ j ∈ O, L80_m213 p (g i) (e j)) +
      (∑ j ∈ I with (g j ∩ g i).card = 1, allOn p (g j \ g i)) ≤ powN n (-51/100)) →
    L80_m227 p O X C D I Y e f g t := by
  intro O C X e f g t mX mC mY mD mI hsmall
  let u := L80_m212 p
  let v := u
  have hu (X Y) : u X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y) := le_rfl
  have hv' := hu
  have hs (X Y) : L80_m222 p X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y) := by
    unfold L80_m222
    split
    · exact L80_m220 p (fun i => ⟨(hp' i).1,(hp' i).2.trans_lt (by norm_num)⟩) X Y
    · exact le_rfl
  let z := fun x : Block n × Fin n => insert x.2 x.1
  have h₀ := (L80_m122 hn h).1
  have hb₀ := L80_m86 hn h
  have hC : C ⊆ ordinary b H := Finset.filter_subset _ _
  have hO : O ⊆ ordinary b H := Finset.filter_subset _ _
  have cC (i) (hi : i ∈ C) : i.card = b := (L80_m166 hn h H i (hC hi)).1
  have cO (i) (hi : i ∈ O) : i.card = b := (L80_m166 hn h H i (hO hi)).1
  have cX (i) (hi : i ∈ X) : i.card = b := (Finset.mem_powersetCard.mp
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
  have cA (i) (hi : i ∈ A) : i.card = b-1 := by
    rcases Finset.mem_union.mp (hc hi) with h|h <;> exact (Finset.mem_powersetCard.mp h).2
  have cY (i) (hi : i ∈ Y) : (z i).card ≤ b := by
    unfold z
    rw [Finset.card_insert_of_notMem (h₁ i hi).2.2,(h₁ i hi).2.1]; omega
  have hf (i) (a) (ha : a ∈ f i) : a ∈ pairs i :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  have hg (i) (hi : i ∈ A) (a) (ha : a ∈ g i) (he : a.card = 2) : a ∈ pairs i :=
    (Finset.mem_sdiff.mp ((Finset.mem_insert.mp ha).resolve_left (by
      intro eq; subst a; exact hb₀ ((cA i hi).symm.trans he)))).1
  have hT (i) (a) (ha : a ∈ t i) : a ∈ pairs (z i) := (Finset.mem_sdiff.mp ha).1
  have hW (i) (hi : i ∈ C) := (Finset.mem_filter.mp hi).2
  have hE (i) (hi : i ∈ O) := (Finset.mem_filter.mp hi).2
  have hnA (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hne : j ≠ i) : j ∉ g i := by
    intro hh
    exact hb₀ ((cA j hj).symm.trans (Finset.mem_powersetCard.mp
      (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hh).resolve_left hne)).1).2)
  have ho {α : Type} (S : Finset α) (a : α → Fam n) (U : α → Block n)
      (hh : ∀ i ∈ S, (U i).card ≤ b) (hh' : ∀ i ∈ S, ∀ j ∈ a i, j.card = 2 → j ∈ pairs (U i))
      {x : ℝ} (mx : (∑ i ∈ S, allOn p (a i)) ≤ powN n x) (hx : x ≤ 51/100)
      (hne : ∀ i ∈ S, ∀ j ∈ O, j ≠ U i) :
      (∑ i ∈ S, ∑ j ∈ O, u (a i) (e j)) ≤ powN n (-2/100) := by
    simpa only [Finset.inter_empty,Finset.card_empty,Finset.sdiff_empty] using
      (L80_m250 hn h hy p hp' S a U hh hh' mx hx u hu (fun _ => O) H ∅
        (fun _ _ => hO) (by simp) hne)
  have mark {α : Type} (S : Finset α) (a : α → Fam n) (U : α → Block n)
      (hh : ∀ i ∈ S, (U i).card ≤ b) (hh' : ∀ i ∈ S, ∀ j ∈ a i, j ∈ pairs (U i))
      {x : ℝ} (mx : (∑ i ∈ S, allOn p (a i)) ≤ powN n x) (hx : x ≤ 79/100)
      (F : Fam n → Fam n → ℝ) (hF : ∀ X Y, F X Y ≤ if Disjoint Y X then 0 else allOn p (X ∪ Y))
      (J : Fam n) (hj : J ⊆ A) : (∑ i ∈ S, ∑ j ∈ J, F (a i) (g j)) ≤ powN n (-2/100) :=
    L80_m251 hn h hM hm R T hr ht W A hc hw p hp' hq₀ hq' hv ht' S a U hh
      (fun i hi j hj _ => hh' i hi j hj) mx F hF (fun _ => J) (fun _ _ => hj)
      (fun i hi j hj' h' => hb₀ ((cA j (hj hj')).symm.trans (Finset.mem_powersetCard.mp
        (hh' i hi j h')).2)) (a := -81/100) (by norm_num) (by linarith only [hx]) (.inl le_rfl)
  have mCX (J : Fam n) (hj : J ⊆ A) :
      (∑ i ∈ J, ∑ j ∈ X, u (g i) (e j)) ≤ powN n (-2/100) := by
    rw [Finset.sum_comm]
    exact mark X e id (fun i hi => (cX i hi).le) (fun _ _ _ ha => (Finset.mem_sdiff.mp ha).1)
      mX (by norm_num) (fun x y => u y x) (L80_m249 p u hu).2 J hj
  have mCA := mark C f id (fun i hi => (cC i hi).le) (fun i _ => hf i) mC (by norm_num) v hv'
  have mYA := mark Y t z cY (fun i _ => hT i) mY (by norm_num) v hv'
  have mDA (V : Block n → Fam n) (hd : ∀ i ∈ D, V i ⊆ A) (hne : ∀ i ∈ D, ∀ j ∈ V i, j ≠ i) :
      (∑ i ∈ D, ∑ j ∈ V i, v (g i) (g j)) ≤ powN n (-2/100) :=
    L80_m251 hn h hM hm R T hr ht W A hc hw p hp' hq₀ hq' hv ht' D g id
      (fun i hi => (cA i (hD hi)).le.trans (Nat.sub_le _ _)) (fun i hi => hg i (hD hi)) mD
      v hv' V hd (fun i hi j hj => hnA i (hD hi) j (hd i hi hj) (hne i hi j hj))
      (a := -81/100) (by norm_num) (by norm_num) (.inl le_rfl)
  refine L80_m229 hn O X C D I Y e f g t p hp' mI hsmall ?_ ?_ ?_
    (L80_m245 hn P Q ha hb Y hY p hp' u hu) ?_ (mCX D hD) (mCX I hI) ?_ ?_
    (mCA D hD) (mCA I hI) ?_ (mYA D hD) (mYA I hI) ?_ ?_ ?_
  · refine ho C f id (fun i hi => (cC i hi).le) (fun i _ j hj _ => hf i j hj)
      mC (by norm_num) ?_
    intro i hi j hj he
    have h' := hE j hj
    rw [he] at h'
    exact zero_ne_one (h'.symm.trans (hW i hi))
  · rw [Finset.sum_comm]
    refine L80_m230 hn p hp' X (fun _ => C) e f (fun x y => u y x) (L80_m249 p u hu).2
      mX (y := -8/10) (by norm_num) ?_
    intro i hi
    refine L80_m237 hn h hy i (cX i hi) H W _ hpw hΔ hB
      ((Finset.filter_subset _ _).trans hC)
      (fun j hj => hW j (Finset.mem_filter.mp hj).1)
      (fun j hj => (L80_m249 p (fun x y => u y x) (L80_m249 p u hu).2).1 _ _
        (Finset.mem_filter.mp hj).2) ?_ p hp'
    intro j hj eq
    subst j
    exact (Finset.mem_sdiff.mp (hC (Finset.mem_filter.mp hj).1)).2 hi
  · refine ho Y t z cY (fun i _ j hj _ => hT i j hj) mY (by norm_num) ?_
    intro i hi j hj he
    have h' := hE j hj
    rw [he] at h'
    exact (h₃ i hi).not_ge (h'.le.trans (by decide))
  · refine ho D g id (fun i hi => (cA i (hD hi)).le.trans (Nat.sub_le _ _))
      (fun i hi => hg i (hD hi)) mD (by norm_num) ?_
    intro i hi j hj he
    have h' := cO j hj
    rw [he] at h'
    change i.card = b at h'
    have := cA i (hD hi)
    omega
  · exact L80_m250 hn h hy p hp' C f id (fun i hi => (cC i hi).le)
      (fun i _ j hj _ => hf i j hj) mC (by norm_num) v hv' (fun i => C.erase i) H W
      (fun i _ => (Finset.erase_subset _ _).trans hC)
      (fun _ _ j hj => (hW j (Finset.mem_erase.mp hj).2).le)
      (fun _ _ _ hj => (Finset.mem_erase.mp hj).1)
  · refine L80_m250 hn h hy p hp' Y t z cY (fun i _ j hj _ => hT i j hj)
      mY (by norm_num) v hv' (fun _ => C) H W (fun _ _ => hC) (fun _ _ j hj => (hW j hj).le) ?_
    intro i hi j hj he
    have h' := hW j hj
    rw [he] at h'
    exact (h₃ i hi).ne h'.symm
  · refine L80_m230 hn p hp' Y (fun i => Y.erase i) t t v hv' mY (y := -3/10) (by norm_num) ?_
    intro i hi
    exact L80_m242 hn h P Q hp hq Y h₁ h₂ p hp' i hi _ (Finset.filter_subset _ _)
      (fun j hj => (L80_m249 p v hv').1 _ _ (Finset.mem_filter.mp hj).2)
  · exact mDA (fun i => D.erase i) (fun _ _ => (Finset.erase_subset _ _).trans hD)
      (fun _ _ _ hj => (Finset.mem_erase.mp hj).1)
  · exact mDA (fun _ => I) (fun _ _ => hI)
      (fun i hi j hj he => Finset.disjoint_left.mp hDI hi (he ▸ hj))
  · refine L80_m251 hn h hM hm R T hr ht W A hc hw p hp' hq₀ hq' hv ht' I g id
      (fun i hi => (cA i (hI hi)).le.trans (Nat.sub_le _ _)) (fun i hi => hg i (hI hi)) mI
      (L80_m222 p) hs (fun i => I.erase i) (fun _ _ => (Finset.erase_subset _ _).trans hI)
      (fun i hi j hj => hnA i (hI hi) j (hI (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1)
      (a := -17/10) (by norm_num) (by norm_num) (.inr ?_)
    intro i hi j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact ⟨cA i (hI hi),hne,fun h' hh => h'.ne (if_pos hh).symm⟩
theorem L80_m253 (c : ℕ) (hc : 4 ≤ c) (W A : Fam n) (ha : ∀ i ∈ A, i.card = c) :
    let I := A.filter fun i => (pairs i ∩ W).card = 0
    let g := fun i => insert i (pairs i \ W)
    (∀ i ∈ I, g i = insert i (pairs i)) ∧
    (∀ i ∈ I, (g i ∩ g i).card ≠ 1) ∧
    (∀ i ∈ I, ∀ j ∈ I, (g j ∩ g i).card = 1 → (pairs i ∩ pairs j).card ≤ 1) ∧
    (∀ i ∈ I, ∀ e ∈ g i, e.card = 2 → e ∈ pairs i) ∧
    (∀ i ∈ I, ∀ j ∈ I, (g j ∩ g i).card = 1 → j ∉ g i) := by
  intro I g
  have hh (i) (hi : i ∈ I) : i.card ≠ 2 := by rw [ha i (Finset.mem_filter.mp hi).1]; omega
  have hg (i) (hi : i ∈ I) : g i = insert i (pairs i) := by
    unfold g
    have hd := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (Finset.mem_filter.mp hi).2)
    have he : pairs i \ W = pairs i := by
      ext e
      exact ⟨fun hx => (Finset.mem_sdiff.mp hx).1,
        fun hx => Finset.mem_sdiff.mpr ⟨hx,Finset.disjoint_left.mp hd hx⟩⟩
    rw [he]
  have hs (i) (hi : i ∈ I) : pairs i ⊆ g i := by rw [hg i hi]; exact Finset.subset_insert _ _
  have hn (i) (hi : i ∈ I) : (g i ∩ g i).card ≠ 1 := by
    rw [Finset.inter_self]
    have h := Finset.card_le_card (hs i hi)
    rw [pairs,Finset.card_powersetCard,ha i (Finset.mem_filter.mp hi).1] at h
    have h₁ := (Nat.choose_le_choose 2 hc).trans h
    have h₂ : 1 < Nat.choose 4 2 := by decide
    omega
  have hn' (i j) (hj : j ∈ I) (h : j ∈ g i) : j = i :=
    (Finset.mem_insert.mp h).resolve_right (fun h' =>
      hh j hj (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h').1).2)
  refine ⟨hg,hn,?_,?_,?_⟩
  · intro i hi j hj h
    rw [Finset.inter_comm] at h
    exact (Finset.card_le_card (Finset.inter_subset_inter (hs i hi) (hs j hj))).trans h.le
  · intro i hi e he hc
    rw [hg i hi] at he
    exact (Finset.mem_insert.mp he).resolve_left (fun eq => hh i hi (eq ▸ hc))
  · intro i hi j hj h hj'
    obtain rfl := hn' i j hj hj'
    exact hn j hj h
theorem L80_m254 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 46/100)
    (hM : 85*n ≤ 100*M) (hm : M ≤ n) (R T : Block n) (hr : R.card = M) (ht : T.card = M)
    (H W O A : Fam n) (ho : O ⊆ ordinary b H)
    (hc : A ⊆ R.powersetCard (b-1) ∪ T.powersetCard (b-1))
    (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ powN n (-817/1000)) (hv : q*nu M (b-1) ≤ n)
    (ht' : ∀ i ∈ A, p i ≤ 2*q) :
    let I := A.filter fun i => (pairs i ∩ W).card = 0
    let g := fun i => insert i (pairs i \ W)
    (∀ i ∈ I, (∑ j ∈ O with ¬Disjoint (free H j) (g i), allOn p (free H j \ g i)) ≤ powN n (-53/100)) ∧
    (∀ i ∈ I, (∑ j ∈ I with (g j ∩ g i).card = 1, allOn p (g j \ g i)) ≤ powN n (-81/100)) := by
  intro I g
  have ha (i) (hi : i ∈ A) : i.card = b-1 := by
    rcases Finset.mem_union.mp (hc hi) with h|h <;> exact (Finset.mem_powersetCard.mp h).2
  have hI : I ⊆ A := Finset.filter_subset _ _
  have hb := (L80_m122 hn h).1
  obtain ⟨_,_,_,hg,he⟩ := L80_m253 _ hb W A ha
  have hi (i) (h : i ∈ I) := (ha i (hI h)).le.trans (Nat.sub_le b 1)
  constructor
  · intro i hi'
    let C := O.filter fun j => ¬Disjoint (free H j) (g i)
    have hh : C ⊆ ordinary b H := (Finset.filter_subset _ _).trans ho
    have h₁ (j) (hj : j ∈ C) : j ≠ i := by
      intro eq
      subst j
      have := (L80_m166 hn h H i (hh hj)).1
      have := ha i (hI hi')
      omega
    simpa only [Finset.sdiff_empty] using L80_m234 hn h hy i (hi i hi') (g i) (hg i hi') H ∅ C
      hh (by simp) (fun j hj => by simpa using (Finset.mem_filter.mp hj).2) h₁ p hp
  · intro i hi'
    refine L80_m235 hn h hM hm i (hi i hi') (g i) (hg i hi') R T hr ht W
      (I.filter fun j => (g j ∩ g i).card = 1) ((Finset.filter_subset _ _).trans (hI.trans hc))
      (fun j hj => .inl ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.le.trans (by decide)))
      ?_ (fun j hj => he i hi' j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
      p hp hq hq' hv (fun j hj => ht' j (hI (Finset.mem_filter.mp hj).1))
      (by norm_num) (fun _ _ => .inl le_rfl)
    intro j hj
    apply Finset.not_disjoint_iff_nonempty_inter.mpr
    apply Finset.card_pos.mp
    change 0 < (g j ∩ g i).card
    rw [(Finset.mem_filter.mp hj).2]; norm_num
theorem L80_m255 (p : Block n → ℝ) (S O I : Fam n) (hi : I ⊆ S)
    (g : Block n → Fam n) (hg : ∀ i ∈ I, g i = insert i (pairs i))
    (h₁ : ∀ i ∈ I, ∀ j ∈ I, (g j ∩ g i).card = 1 → (pairs i ∩ pairs j).card ≤ 1)
    (H : Fam n) :
    let r := fun i => (Fintype.equivFin (Block n) i).val
    let V := fun i => I.filter fun j => r i < r j ∧ (g j ∩ g i).card = 1
    let E := fun i => insert i (pairs i)
    ∃ J G : Block n → Fam n, (∀ i ∈ S, J i ⊆ O) ∧ (∀ i ∈ S, G i ⊆ S) ∧
      (∀ i ∈ S, ∀ j ∈ G i, i ∉ G j) ∧
      (∀ i ∈ S, ∀ j ∈ G i, (pairs i ∩ pairs j).card ≤ 1) ∧
      (∑ i ∈ I, ∑ j ∈ O, L80_m214 p (g i) (free H j)) =
        (∑ i ∈ S, ∑ j ∈ J i, L80_m214 p (E i) (free H j)) ∧
      (∑ i ∈ I, ∑ j ∈ V i, L80_m214 p (g i) (g j)) =
        (∑ i ∈ S, ∑ j ∈ G i, L80_m214 p (E i) (E j)) := by
  intro r V E
  let J := fun i => if i ∈ I then O else ∅
  let G := fun i => if i ∈ I then V i else ∅
  have hh (i j) (h : j ∈ G i) : i ∈ I ∧ j ∈ I ∧ r i < r j ∧ (g j ∩ g i).card = 1 := by
    by_cases hi : i ∈ I
    · exact ⟨hi,Finset.mem_filter.mp (show j ∈ V i by simpa [G,hi] using h)⟩
    · simp [G,hi] at h
  refine ⟨J,G,fun i _ => ?_,fun i _ j h => hi (hh i j h).2.1,
    fun i _ j h h' => (hh i j h).2.2.1.not_ge (hh j i h').2.2.1.le,
    fun i _ j h => h₁ i (hh i j h).1 j (hh i j h).2.1 (hh i j h).2.2.2,?_,?_⟩
  · unfold J
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  · rw [← Finset.sum_subset hi (f := fun i => ∑ j ∈ J i, L80_m214 p (E i) (free H j))
      (fun i _ h => by simp [J,h])]
    exact Finset.sum_congr rfl fun i h => by simp only [J,h,if_true,hg i h,E]
  · rw [← Finset.sum_subset hi (f := fun i => ∑ j ∈ G i, L80_m214 p (E i) (E j))
      (fun i _ h => by simp [G,h])]
    refine Finset.sum_congr rfl fun i h => ?_
    rw [show G i = V i from if_pos h]
    exact Finset.sum_congr rfl fun j hj => by rw [hg i h,hg j (Finset.mem_filter.mp hj).1]
theorem L80_m256 (p : Block n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1)
    (b : ℕ) (H W S D I : Fam n) (hd : D ⊆ S) (hi : I ⊆ S)
    (F : Finset (Block n × Fin n))
    (hf : ∀ x ∈ F, ∀ Z : Fam n, (∀ V ∈ tests b H, ¬free H V ⊆ Z ∪ W) → ¬star x.1 x.2 ⊆ Z) :
    let O := (ordinary b H).filter fun i => (pairs i ∩ W).card = 0
    let X := exceptional b H
    let C := (ordinary b H).filter fun i => (pairs i ∩ W).card = 1
    let Z := (ordinary b H).filter fun i => 1 ≤ (pairs i ∩ W).card
    let e := free H
    let f := fun i => free H i \ W
    let g := fun i => insert i (pairs i \ W)
    let t := fun x : Block n × Fin n => star x.1 x.2
    let r := fun i => (Fintype.equivFin (Block n) i).val
    let G := fun i => I.filter fun j => r i < r j ∧ (g j ∩ g i).card = 1
    let A := fun R => (∀ U ∈ tests b H, ¬free H U ⊆ R ∪ W) ∧
      ∀ i ∈ S, i ∈ R → ¬pairs i ⊆ R ∪ W ∪ inside H
    let L := fun R => ∀ U ∈ tests b H, ¬free H U ⊆ R
    (∀ i ∈ Z, allOn p (e i) ≤ 1/2) →
    L80_m227 p O X C D I F e f g t →
    probBits p A ≤ Real.exp ((∑ i ∈ Z, (allOn p (e i) + 2*(allOn p (e i))^2)) +
      (-(∑ i ∈ C, allOn p (f i)) - (∑ i ∈ F, allOn p (t i)) -
      (∑ i ∈ D, allOn p (g i)) - (∑ i ∈ I, allOn p (g i)) +
      (∑ i ∈ I, ∑ j ∈ O, L80_m214 p (g i) (e j)) +
      (∑ i ∈ I, ∑ j ∈ G i, L80_m214 p (g i) (g j)) + eps n/20)) * probBits p L := by
  intro O X C Z e f g t r G A L hz hv
  let B := fun R => L80_m77 O e R ∧ L80_m77 X e R
  let B' := fun R => (((B R ∧ L80_m77 C f R) ∧ L80_m77 F t R) ∧ L80_m77 D g R) ∧ L80_m77 I g R
  have htop : probBits p A ≤ probBits p B' := by
    refine L80_m69 p hp _ _ ?_
    intro R h
    have h₁ (U) (hu : U ∈ tests b H) (hs : e U ⊆ R) :=
      h.1 U hu (hs.trans Finset.subset_union_left)
    have ho : L80_m77 O e R :=
      fun _ hu => h₁ _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have hx : L80_m77 X e R := fun _ hu => h₁ _ (Finset.mem_filter.mp hu).1
    have h₂ := L80_m149 W S H R h.2
    refine ⟨⟨⟨⟨⟨ho,hx⟩,?_⟩,fun x hu => hf x hu R h.1⟩,fun _ hu => h₂ _ (hd hu)⟩,
      fun _ hu => h₂ _ (hi hu)⟩
    intro U hu hs
    apply h.1 U (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    intro a ha
    by_cases hw : a ∈ W
    · exact Finset.mem_union.mpr (.inr hw)
    · exact Finset.mem_union.mpr (.inl (hs (Finset.mem_sdiff.mpr ⟨ha,hw⟩)))
  have hb (R T) (ht : R ⊆ T) (h : B T) : B R :=
    ⟨fun i h' hs => h.1 i h' (hs.trans ht),fun i h' hs => h.2 i h' (hs.trans ht)⟩
  have hden := (L80_m219 p hp B hb Z e hz).trans (L80_m69 p hp _ L (by
    rintro R ⟨⟨ho,hx⟩,hz⟩ U hu
    by_cases h : U ∈ X
    · exact hx U h
    have hu' : U ∈ ordinary b H := Finset.mem_sdiff.mpr ⟨hu,h⟩
    rcases Nat.eq_zero_or_pos (pairs U ∩ W).card with h|h
    · exact ho U (Finset.mem_filter.mpr ⟨hu',h⟩)
    · exact hz U (Finset.mem_filter.mpr ⟨hu',h⟩)))
  unfold L80_m227 at hv
  refine (htop.trans hv).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le))
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (L80_m68 p hp _)
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  exact le_of_eq (by ring)
theorem L80 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (ht : bitTilt b H) (ha : Normal b H M K r)
    (hf : Forcing b H M K r) (loss : BitLoss) :
    (denseTrial b k y H M K r).Far (fibers b H) := by
  by_cases hy : y ≤ 46/100
  · let c := b-1
    let V := nu M c
    let B := (r c : ℝ)
    let q := B/V
    let f := edgesIn c r
    let a := 2*(q*V*d c-f)/d M
    let ξ := -f/d M
    let α := powN n (-9/10) + 2*q
    have hc := (L80_m46 hn h).1
    have hN := (L80_m47 hn M u.params.1).2
    obtain ⟨h₁,h₂,h₃,_⟩ := L80_m63 hn h u
    obtain ⟨_,hq,hq₀,_,h₄,h₅,_⟩ := L80_m65 hn h hm u
    have hq' := hq₀.trans (L80_m49 hn (y := -489/1000) (by norm_num))
    have hα : 0 ≤ α := add_nonneg (by unfold powN; positivity)
      (mul_nonneg (by norm_num) hq)
    refine L80_m25 ha hc (3*powN n (-489/1000)) α (by unfold powN; positivity)
      hα (L80_m61 hn h H) hN ?_ ?_
    · simp only [if_pos hy]
      refine ⟨h₁,?_,h₃,h₄⟩
      dsimp only [α,q,V,B,c]
      linarith only [h₂,hq']
    intro i hi j hj
    have unpack (s : Item n) (hs : s ∈ (denseTrial b k y H M K r).C) :
        (leftV s.1).card = M ∧ s.2 ∈ shapes (leftV s.1) K c r ∧ admB b H s.2 := by
      change s ∈ tokens (retained b k y H M K) K c r (admB b H) at hs
      obtain ⟨hd,h'⟩ := (Finset.mem_filter.mp hs).2
      exact ⟨(Finset.mem_filter.mp hd).2.1,h'⟩
    obtain ⟨hr,hP,haP⟩ := unpack i hi
    obtain ⟨htR,hQ,haQ⟩ := unpack j hj
    let R := leftV i.1
    let T := leftV j.1
    let P := i.2
    let Q := j.2
    let W := (inside P \ inside H) ∪ (inside Q \ inside H)
    let l₀ := (R ∩ T).card
    let v := -(∑ e ∈ W, penalty b H e) - 2*(B*n/pwr c) +
      q^2*(V + nu l₀ c) - q*(2*B + (countIn c P T + countIn c Q R)) +
      bigJ c P Q * α + 11*eps n/100
    simp only [if_pos hy]
    refine (L80_m38 u.he ht R T hr htR P Q q a ξ v h₅ ?_).trans ?_
    · intro W x p Z₀ z m t₀ U
      let X := clean c H R
      let Y := clean c H T
      let S := X ∪ Y
      let w := fun i => q*((if i ∈ X then (1:ℝ) else 0)+(if i ∈ Y then (1:ℝ) else 0))
      let p' := fun i => if i ∈ S then 1-Real.exp (-w i) else p i
      let A := (S ∩ (P ∪ Q)) ∪ S.filter (fun i => (pairs i ∩ W).card ≤ 1)
      have hM := u.params.1
      have hc := (L80_m122 hn h).1
      have h₀ : a ≤ 0 := (L80_m133 hn h hm u).2.2.2.2.2.2
      have hx (e) : x e ≤ 0 := (L80_m111 (free H R) (free H T) e (δ := -(2*a)) (neg_neg _).le h₀).2
      have hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2 := L80_m154 x hx
      have hq : 0 ≤ q := (L80_m65 hn h hm u).2.1
      have hq' : q ≤ powN n (-817/1000) := (L80_m65 hn h hm u).2.2.1
      have hv : q*nu M c ≤ n :=
        (L80_m65 hn h hm u).2.2.2.1.le.trans (L80_m48 hn h u).1
      have hq₂ : 2*q ≤ 1/2 := by
        have hh := L80_m50 hn (a := 4) (x := -817/1000) (y := 0) (by norm_num) (by norm_num)
        rw [show powN n 0 = 1 from Real.rpow_zero _] at hh
        linarith only [hh,hq']
      have hpr (i) (hi : i ∈ S) : 0 ≤ p' i ∧ p' i ≤ 2*q := by
        have h₁ : 0 ≤ w i ∧ w i ≤ 2*q := L80_m101 X Y i hq
        dsimp only [p']
        rw [if_pos hi]
        exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁.1)),
          by linarith only [Real.add_one_le_exp (-w i),h₁.2]⟩
      have hp' (i) : 0 ≤ p' i ∧ p' i ≤ 1/2 := by
        by_cases h : i ∈ S
        · exact ⟨(hpr i h).1,(hpr i h).2.trans hq₂⟩
        · simpa only [p',if_neg h] using hp i
      obtain ⟨hd,hpair,hW,hΔ,hB⟩ := L80_m130 hn h u hP hQ
      have hW' : W ⊆ free H Finset.univ := fun e he => Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hpair e (Finset.mem_union.mpr (.inl he))⟩,
          Finset.disjoint_left.mp hd he⟩
      let O := (ordinary b H).filter fun i => (pairs i ∩ W).card = 0
      let D := A.filter fun i => (pairs i ∩ W).card ≠ 0
      let I := A.filter fun i => (pairs i ∩ W).card = 0
      let e := free H
      let l := fun i => free H i \ W
      let g := fun i => insert i (pairs i \ W)
      let t := fun x : Block n × Fin n => star x.1 x.2
      have hO : O ⊆ ordinary b H := Finset.filter_subset _ _
      have hI : I ⊆ A := Finset.filter_subset _ _
      have hD : D ⊆ A := Finset.filter_subset _ _
      have hDI : Disjoint D I := Finset.disjoint_left.mpr fun i hd hi =>
        (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hi).2
      have hA : A ⊆ S := by
        intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · exact (Finset.mem_inter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      have hAS : A ⊆ R.powersetCard c ∪ T.powersetCard c :=
        hA.trans (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hAP (i) (hi : i ∈ A) : p' i ≤ 2*q := (hpr i (hA hi)).2
      have hw (i) (hi : i ∈ A) : (pairs i ∩ W).card ≤ 1 ∨ pairs i ⊆ W := by
        rcases Finset.mem_union.mp hi with h|h
        · exact .inr ((L80_m146 c hc H P Q R T).1 _ h)
        · exact .inl (Finset.mem_filter.mp h).2
      obtain ⟨F,htop,hF,hFc,hFY,hFT,hFO,hFW⟩ := L80_m243 hn h u P Q R T hP hQ
      obtain ⟨hg,_,hg₂,_⟩ := L80_m253 c hc W A
        (fun i hi => (L80_m145 c H R T (hA hi)).1)
      obtain ⟨hr₁,hr₂⟩ := L80_m254 hn h hy hM u.params.2.1 R T hr htR H W O A hO hAS
        p' hp' hq hq' hv hAP
      have mX : (∑ i ∈ exceptional b H, allOn p' (free H i)) ≤ powN n (56/100) :=
        (Finset.sum_le_sum (fun i _ => (L80_m151 p' hp' (free H i)).2.1)).trans u.hg.1.2.2
      have mC := L80_m246 hn h hy H W hd hW hW' p' hp'
      have mF := L80_m244 hn h F hFc (fun i hi => (hFT i hi).2) p' hp'
      have mD := L80_m248 hn h hm u P Q R T hr htR hP hQ p' hp' (fun i hi => (hpr i hi).2)
      have mI := L80_m193 hn (L80_m86 hn h) R T hr htR I W (hI.trans hAS)
        (fun _ hi => (Finset.mem_filter.mp hi).2.le.trans (by decide)) p' hp' q hq hv
        (fun i hi => hAP i (hI hi))
      have layer := L80_m252 hn h hy hM u.params.2.1 R T hr htR H W P Q (L80_m17 hP).1 (L80_m17 hQ).1
        haP haQ hpair hΔ hB A D I hAS hw hD hI hDI p' hp' hq hq' hv hAP F hFY hFT hFO hFW
        mX mC mF mD mI (by
          intro i hi
          have h₁ := hr₁ i hi
          rw [Finset.sum_filter] at h₁
          have h₂ := hr₂ i hi
          simp only [L80_m213,ite_not] at h₁ ⊢
          linarith only [h₁,h₂,L80_m49 hn (show (-81:ℝ)/100 ≤ -53/100 by norm_num),
            L80_m50 hn (x := -53/100) (y := -51/100) (a := 2) (by norm_num) (by norm_num)])
      have hh (i) : 0 ≤ p' i ∧ p' i < 1 := ⟨(hp' i).1,(hp' i).2.trans_lt (by norm_num)⟩
      have hnum := L80_m256 p' hh b H W S D I (hD.trans hA) (hI.trans hA) F htop
        (fun i hi => L80_m188 hn h H R T p w hp i (Finset.mem_filter.mp hi).1) layer
      have hne := L80_m86 hn h
      have hpe (i) (hi : i ∈ pairs (Finset.univ : Block n)) : p i = p' i := by
        have hns : i ∉ S := fun h' => hne (((L80_m145 c H R T h').1).symm.trans
          (Finset.mem_powersetCard.mp hi).2)
        exact (if_neg hns).symm
      rw [L80_m85 b H p p' hpe]
      refine ((L80_m84 b H W R T p q hne).le.trans hnum).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (L80_m68 p' hh _))
      obtain ⟨J,G,hJ,hG,hord,hcard,he₁,he₂⟩ := L80_m255 p' S O I (hI.trans hA) g hg hg₂ H
      have hm₁ := L80_m162 hn h hm u hr htR hP hQ haP haQ J G
        (fun i h' => (hJ i h').trans hO) hG hord hcard
      have hm₂ := L80_m187 hn h hy hm u hP hQ haP haQ
      have he := (L80_m147 c hne H R T p w).1
      have he₃ (i) : allOn p' (free H i) = allOn p (free H i) :=
        he _ fun _ hu => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2
      have he₄ (i) : allOn p' (free H i \ W) = allOn p (free H i \ W) :=
        he _ fun _ hu => (Finset.mem_powersetCard.mp
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1).2
      have he₅ (i) (v) : allOn p' (star i v) = allOn p (star i v) :=
        he _ fun _ hu => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2
      have hsplit : (∑ i ∈ I, allOn p' (g i)) + (∑ i ∈ D, allOn p' (g i)) =
          ∑ i ∈ A, allOn p' (g i) :=
        Finset.sum_filter_add_sum_filter_not A (fun i => (pairs i ∩ W).card = 0) _
      try dsimp only
      rw [he₁,he₂,hF (allOn p')]
      simp only [he₃,he₄,he₅]
      unfold L80_m214
      try dsimp only at hm₁ hm₂
      refine le_trans ?_ ((add_le_add hm₂ hm₁).trans ?_)
      · linarith only [hsplit]
      · dsimp only [v,t₀,a,q,f,B,V,c,U,l₀,m,ξ,α]
        exact le_of_eq (by ring)
    · apply Real.exp_le_exp.mpr
      dsimp only [v,W,l₀,R,T,P,Q,q,V,B,c,ξ,f,α]
      have he : 0 ≤ eps n := div_nonneg (L11 n) (by norm_num)
      linarith only [he]
  · exact L80_m64 hn h hm u ht ha hf (lt_of_not_ge hy)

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
theorem OMA.solution : OMA.R_erdos_1156_R3_H4_R1.H3 := by
  intro n b y hn h1 h2 h3 h4 p
  have h : Dense n b y := ⟨h1,h2,h3,h4⟩
  have hp : p = pad y := by
    unfold p pad rho row
    split_ifs <;> rfl
  intro k H M K r hmem
  obtain ⟨u,ht,loss,cat⟩ := (eligible_iff hp).mp hmem
  have hm := L52 h
  intro hc
  obtain ⟨ha,hf⟩ := controlled_iff.mp hc
  rw [data_eq hp]
  exact L80 hn h hm u ht ha hf loss
