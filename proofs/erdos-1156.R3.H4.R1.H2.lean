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
def Trial.First (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, (1-eps n)*T.raw i ≤ av s (T.term i)
def Trial.Close (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤ T.raw i * T.loss * T.nearCost i j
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
def plainTerm (b : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile)
    (i : Item n) (G : Graph n) (l : ℕ) :=
  let c := b-1
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/d M
  if proper G i.2 then
    (domainTilt b H (leftV i.1) q h G)^l / normalizer b H K r (leftV i.1) else 0
def Singles (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  let T := denseTrial b k y H M K r
  ∀ i ∈ T.C,
    |av (fibers b H) (fun G => plainTerm b y H M K r i G 1) - T.raw i| ≤
      eps n/2 * T.raw i ∧
    av (fibers b H) (fun G => plainTerm b y H M K r i G 2) ≤
      Real.exp (powN n (19/100))*T.raw i
theorem L78_aux3 {α : Type} (s : Finset α) (f : α → ℝ) (z : ℝ) :
    av s (fun x => f x / z) = av s f / z := by
  unfold av
  rw [← Finset.sum_div]
  ring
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
theorem L78_aux59 (u : Batch n b k y H M K r) :
    let c := b-1
    let V := nu M c
    let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
    0 ≤ q ∧ 2*(q*V*d c - edgesIn c r)/d M ≤ 0 := by
  let c := b-1
  let V := nu M c
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  have hV : 0 ≤ V := by unfold V nu; positivity
  have hq : 0 ≤ q := by unfold q; split <;> positivity
  have hq' : q * V ≤ r c := by
    unfold q
    split
    · by_cases h : V = 0
      · simp [h]
      rw [div_mul_cancel₀ _ h]
    simp
  have hc : c ∈ Finset.Icc 1 c := by
    apply Finset.mem_Icc.mpr
    refine ⟨?_,le_rfl⟩
    have hx := u.params.2.2.2.2.1
    by_contra! hh
    have he : b-1 = 0 := by unfold c at hh; omega
    rw [he,Nat.cast_zero] at hx
    linarith only [hx, show (0 : ℝ) ≤ M/(K:ℝ) by positivity]
  have hd (i : ℕ) : 0 ≤ d i := Nat.cast_nonneg _
  have hs : (r c : ℝ)*d c ≤ edgesIn c r :=
    Finset.single_le_sum (f := fun i => (r i : ℝ)*d i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hd i)) hc
  refine ⟨hq,div_nonpos_of_nonpos_of_nonneg ?_ (hd M)⟩
  change 2 * (q*V*d c - edgesIn c r) ≤ 0
  linarith only [hs,mul_le_mul_of_nonneg_right hq' (hd c)]
section
open Finset
open Real (exp log)
variable {R U X Y Z V : Block n} {P T W S : Fam n}
lemma L78_m1 (G:Graph n) (U:Block n):
   indep G U↔pairs U⊆absent G univ:=by
 constructor
 · intro h e he
   have hs:=(mem_powersetCard.mp he).1
   exact mem_filter.mpr ⟨mem_powersetCard.mpr
     ⟨subset_univ _,(mem_powersetCard.mp he).2⟩,
     fun u hu v hv=>h u (hs hu) v (hs hv)⟩
 · intro h u hu v hv huv
   have hn:u≠v:=by
     intro he
     subst v
     exact G.loopless.irrefl u huv
   have he:({u,v}:Block n)∈pairs U:=by
     apply mem_powersetCard.mpr
     exact ⟨insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩,
       card_pair hn⟩
   exact (mem_filter.mp (h he)).2 u (by simp) v (by simp) huv
lemma L78_m2 (G:Graph n) (P:Fam n):
   proper G P↔inside P⊆absent G univ:=by
 constructor
 · intro h e he
   obtain ⟨U,hU,he⟩:=mem_biUnion.mp he
   exact (L78_m1 G U).mp (h U hU) he
 · intro h U hU
   apply (L78_m1 G U).mpr
   intro e he
   exact h (mem_biUnion.mpr ⟨U,hU,he⟩)
lemma L78_m3 (he:(fibers b H).Nonempty) (G:Graph n):
   G∈fibers b H↔inside H⊆absent G univ∧
     ∀ U∈tests b H,¬ free H U⊆absent G univ:=by
 have mem (J:Graph n) (U:Block n):
     U∈family b J↔U.card=b∧indep J U:=by simp [family]
 have hs (U:Block n) (hU:U∈H):U.card=b:=by
   obtain ⟨J,hJ⟩:=he
   simp only [fibers,fiber,mem_filter,mem_univ,true_and] at hJ
   rw [← hJ] at hU
   exact ((mem J U).mp hU).1
 have hr (h:inside H⊆absent G univ) (U:Block n):
     free H U⊆absent G univ→indep G U:=by
   intro hu
   apply (L78_m1 G U).mpr
   intro e he'
   by_cases h':e∈inside H
   · exact h h'
   exact hu (Finset.mem_sdiff.mpr ⟨he',h'⟩)
 simp only [fibers,fiber,mem_filter,mem_univ,true_and]
 constructor
 · intro h
   have hp:inside H⊆absent G univ:=(L78_m2 G H).mp (by
     intro U hU
     rw [← h] at hU
     exact ((mem G U).mp hU).2)
   refine ⟨hp,?_⟩
   intro U hU hu
   obtain ⟨hm,hno⟩:=Finset.mem_sdiff.mp hU
   apply hno
   rw [← h,mem]
   exact ⟨(mem_powersetCard.mp hm).2,hr hp U hu⟩
 · rintro ⟨hp,h⟩
   ext U
   rw [mem]
   constructor
   · rintro ⟨hU,hG⟩
     by_contra hno
     apply h U (Finset.mem_sdiff.mpr
       ⟨mem_powersetCard.mpr ⟨subset_univ _,hU⟩,hno⟩)
     intro e he'
     exact (L78_m1 G U).mp hG (Finset.mem_sdiff.mp he').1
   · intro hU
     exact ⟨hs U hU,(L78_m2 G H).mpr hp U hU⟩
lemma L78_m4 (G J:Graph n)
   (h:absent G univ=absent J univ):G=J:=by
 ext u v
 by_cases huv:u=v
 · simp [huv]
 have h₁ (A:Graph n):
     ({u,v}:Block n)∈absent A univ↔¬ A.Adj u v:=by
   simp [absent,pairs,mem_powersetCard,huv,indep,SimpleGraph.adj_comm]
 have hh:¬G.Adj u v↔¬J.Adj u v:=by rw [← h₁,← h₁,h]
 exact not_iff_not.mp hh
lemma L78_m5 (S:Fam n) (hs:S⊆pairs (univ:Block n)):
   ∃ G:Graph n,absent G univ=S:=by
 let G:Graph n:=
   { Adj:=fun u v=>u≠v∧({u,v}:Block n)∉S
     symm:=by
       constructor
       intro u v h
       have hc:({v,u}:Block n)={u,v}:=by ext; simp [or_comm]
       exact ⟨h.1.symm,by rw [hc]; exact h.2⟩
     loopless:=by
       constructor
       exact fun _ h=>h.1 rfl }
 refine ⟨G,?_⟩
 ext e
 by_cases he:e∈pairs (univ:Block n)
 · obtain ⟨u,v,hn,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp he).2
   have h₁:indep G {u,v}↔¬G.Adj u v:=by
     simp [indep,SimpleGraph.adj_comm]
   rw [absent,mem_filter,h₁]
   simp [he,G,hn]
 · exact ⟨fun h=>(he (mem_filter.mp h).1).elim,fun h=>(he (hs h)).elim⟩
lemma L78_m6 {α:Type} [Fintype α] [DecidableEq α] (p:α→ℝ) (S:Finset α):
   allOn p S*(∏ e∈univ\S,(1-p e))=
     ∏ e,if e∈S then p e else 1-p e:=by
 rw [prod_ite,filter_notMem_eq_sdiff]
 simp [allOn]
lemma L78_m7 (p:Block n→ℝ) (G:Graph n):
   let D:=pairs (univ:Block n)
   let q (e:Block n):=if e∈D then p e else 0
   let S:=absent G univ
   allOn q S*(∏ e∈univ\S,(1-q e))=likelihood p G:=by
 intro D q S
 rw [L78_m6 q S]
 have hh:∀ e,(if e∈S then q e else 1-q e)=
     (if e∈D then (if indep G e then p e else 1-p e) else 1):=by
   intro e
   have hm:e∈S↔e∈D∧indep G e:=mem_filter
   by_cases hd:e∈D <;> simp [hm,q,hd]
 simp only [hh]
 rw [prod_ite_mem]
 simp [D,likelihood]
lemma L78_m8 (p:Block n→ℝ) (w:Fam n→ℝ):
   let D:=pairs (univ:Block n)
   let q (e:Block n):=if e∈D then p e else 0
   (∑ G∈allG n,likelihood p G*w (absent G univ))=
     ∑ S:Fam n,(allOn q S*(∏ e∈univ\S,(1-q e)))*w S:=by
 intro D q
 let wt (S:Fam n):=(allOn q S*(∏ e∈univ\S,(1-q e)))*w S
 calc
   _=∑ S∈D.powerset,wt S:=by
     refine sum_bij (fun G _=>absent G univ) ?_ ?_ ?_ ?_
     · intro G _
       exact mem_powerset.mpr fun _ he=>(mem_filter.mp he).1
     · exact fun G _ J _ he=>L78_m4 G J he
     · intro S hs
       obtain ⟨G,hG⟩:=L78_m5 S (mem_powerset.mp hs)
       exact ⟨G,mem_univ G,hG⟩
     · intro G _
       unfold wt
       rw [L78_m7 p G]
   _=_:=by
     apply sum_subset (subset_univ _)
     intro S _ hn
     have:∃ e∈S,e∉D:=by
       by_contra! h
       exact hn (mem_powerset.mpr (fun _ he=>h _ he))
     obtain ⟨e,he,hd⟩:=this
     have hz:allOn q S=0:=prod_eq_zero he (if_neg hd)
     change wt S=0
     simp [wt,hz]
lemma L78_m9 {α:Type} [Fintype α] [DecidableEq α] (p q:α→ℝ) (e:α)
   (he:∀ i,i≠e→q i=p i) (f g:Finset α→ℝ)
   (hfg:∀ S:Finset α,q e*f (insert e S)+(1-q e)*f (S.erase e)=
     p e*g (insert e S)+(1-p e)*g (S.erase e)):
   (∑ S:Finset α,(allOn q S*(∏ i∈univ\S,(1-q i)))*f S)=
   ∑ S:Finset α,(allOn p S*(∏ i∈univ\S,(1-p i)))*g S:=by
 let T (S:Finset α):=if e∈S then S.erase e else insert e S
 have hinv (S:Finset α):T (T S)=S:=by
   by_cases hm:e∈S
   · simp [T,hm]
   · simp [T,hm]
 let τ:Finset α ≃ Finset α:=⟨T,T,hinv,hinv⟩
 let P (u:α→ℝ) (S:Finset α):=allOn u S*∏ i∈univ\S,(1-u i)
 let F (S:Finset α):=P q S*f S
 let G (S:Finset α):=P p S*g S
 let v (u:α→ℝ) (S:Finset α) (i:α):=if i∈S then u i else 1-u i
 let D:=(univ:Finset α).erase e
 let B (S:Finset α):=∏ i∈D,v p S i
 have hp (u:α→ℝ) (S:Finset α):P u S=v u S e*∏ i∈D,v u S i:=by
   unfold P
   rw [L78_m6]
   exact (mul_prod_erase univ (v u S) (mem_univ e)).symm
 have hi (u:α→ℝ) (hu:∀ i,i≠e→u i=p i) (S:Finset α):
     P u (insert e S)=u e*B S:=by
   rw [hp,show v u (insert e S) e=u e by simp [v]]
   congr 1
   apply prod_congr rfl
   intro i hm
   have h:=(mem_erase.mp hm).1
   simp [v,h,hu i h]
 have hd (u:α→ℝ) (hu:∀ i,i≠e→u i=p i) (S:Finset α):
     P u (S.erase e)=(1-u e)*B S:=by
   rw [hp,show v u (S.erase e) e=1-u e by simp [v]]
   congr 1
   apply prod_congr rfl
   intro i hm
   have h:=(mem_erase.mp hm).1
   simp [v,h,hu i h]
 have hpair (S:Finset α):
     F (insert e S)+F (S.erase e)=G (insert e S)+G (S.erase e):=by
   unfold F G
   rw [hi q he,hd q he,hi p (fun _ _=>rfl),hd p (fun _ _=>rfl)]
   calc
     _=B S*(q e*f (insert e S)+(1-q e)*f (S.erase e)):=by ring
     _=_:=by rw [hfg]; ring
 have hsum:(∑ S,(F S+F (τ S)))=∑ S,(G S+G (τ S)):=by
   apply sum_congr rfl
   intro S _
   change F S+F (T S)=G S+G (T S)
   by_cases hs:e∈S
   · simpa [T,hs] using hpair S
   · rw [add_comm,add_comm (G S)]
     simpa [T,hs] using hpair S
 rw [sum_add_distrib,sum_add_distrib,τ.sum_comp F,τ.sum_comp G] at hsum
 change (∑ S,F S)=∑ S,G S
 linarith only [hsum]
lemma L78_m10 (p:Block n→ℝ) (e:Block n)
   (he:e∈pairs (univ:Block n)) (w:Fam n→ℝ):
   (∑ G∈allG n,likelihood p G *
     (if e∈absent G univ then w (absent G univ) else 0))=
   p e*∑ G∈allG n,likelihood p G*w (insert e (absent G univ)):=by
 let u (i:Block n):=if i∈pairs (univ:Block n) then p i else 0
 let f (S:Fam n):=if e∈S then w S else 0
 let g (S:Fam n):=w (insert e S)
 change (∑ G∈allG n,likelihood p G*f (absent G univ))=
   p e*∑ G∈allG n,likelihood p G*g (absent G univ)
 rw [L78_m8 p f,L78_m8 p g,mul_sum]
 have hh (S:Fam n):
     u e*f (insert e S)+(1-u e)*f (S.erase e)=
     u e*(p e*g (insert e S))+(1-u e)*(p e*g (S.erase e)):=by
   by_cases hs:e∈S <;> simp [u,f,g,he,hs] <;> ring
 apply (L78_m9 u u e (fun _ _=>rfl) f (fun S=>p e*g S) hh).trans
 exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
lemma L78_m11 (p:Block n→ℝ) (W:Fam n)
   (hs:W⊆pairs (univ:Block n)) (w:Fam n→ℝ):
   (∑ G∈allG n,likelihood p G *
     (if W⊆absent G univ then w (absent G univ) else 0))=
   (∏ e∈W,p e)*∑ G∈allG n,likelihood p G*w (absent G univ∪W):=by
 induction W using Finset.induction_on generalizing w with
 | empty=>simp
 | @insert e W hn ih=>
   obtain ⟨he,hW⟩:=insert_subset_iff.mp hs
   have ht (A:Fam n):W⊆insert e A↔W⊆A:=by
     constructor
     · intro h f hf
       rcases mem_insert.mp (h hf) with rfl | hf'
       · exact (hn hf).elim
       · exact hf'
     · exact fun h f hf=>mem_insert.mpr (Or.inr (h hf))
   calc
     _=p e*∑ G∈allG n,likelihood p G *
         (if W⊆insert e (absent G univ) then
           w (insert e (absent G univ)) else 0):=by
       rw [← L78_m10 p e he (fun A=>if W⊆A then w A else 0)]
       apply sum_congr rfl
       intro G _
       by_cases h:e∈absent G univ <;> simp [insert_subset_iff,h]
     _=_:=by
       simp only [ht]
       rw [ih hW (fun A=>w (insert e A)),prod_insert hn,mul_assoc]
       simp only [union_insert]
lemma L78_m12 (he:(fibers b H).Nonempty) (p:Block n→ℝ)
   (P:Fam n) (w:Fam n→ℝ):
   let W:=inside P\inside H
   (∑ G∈fibers b H,likelihood p G *
     (if proper G P then w (absent G univ) else 0))=
   ((∏ e∈inside H,p e)*(∏ e∈W,p e)) *
     ∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
       likelihood p G*w ((absent G univ∪W)∪inside H):=by
 let W:=inside P\inside H
 let A (G:Graph n):=absent G univ
 let C (S:Fam n):=∀ U∈tests b H,¬ free H U⊆S
 let V:=inside H∪W
 have hs (Q:Fam n):inside Q⊆pairs (univ:Block n):=by
   intro e he'
   obtain ⟨U,_,hu⟩:=mem_biUnion.mp he'
   exact mem_powersetCard.mpr
     ⟨subset_univ _,(mem_powersetCard.mp hu).2⟩
 have hv:V⊆pairs (univ:Block n):=
   union_subset (hs H) (fun _ h=>hs P (Finset.mem_sdiff.mp h).1)
 have hsub (S:Fam n):V⊆S↔inside H⊆S∧inside P⊆S:=by
   constructor
   · intro h
     refine ⟨fun _ hh=>h (mem_union.mpr (.inl hh)),?_⟩
     intro e he'
     by_cases hh:e∈inside H
     · exact h (mem_union.mpr (.inl hh))
     exact h (mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨he',hh⟩)))
   · exact fun h=>union_subset h.1 (fun _ he'=>h.2 (Finset.mem_sdiff.mp he').1)
 have hdis:Disjoint (inside H) W:=
   disjoint_left.mpr fun _ hi hw=>(Finset.mem_sdiff.mp hw).2 hi
 have hc (S:Fam n):C (S∪inside H)↔C S:=by
   constructor
   · exact fun h U hu h'=>h U hu fun _ h₀=>mem_union.mpr (.inl (h' h₀))
   · intro h U hu h'
     apply h U hu
     intro e he'
     exact (mem_union.mp (h' he')).resolve_right (Finset.mem_sdiff.mp he').2
 have hset:fibers b H=(allG n).filter (fun G=>G∈fibers b H):=by
   ext G
   simp [allG]
 let g (S:Fam n):=if C S then w S else 0
 calc
   _=∑ G∈allG n,likelihood p G*(if V⊆A G then g (A G) else 0):=by
     rw [hset,sum_filter]
     apply sum_congr rfl
     intro G _
     have hfi:G∈fibers b H↔inside H⊆A G∧C (A G):=L78_m3 he G
     have hpr:proper G P↔inside P⊆A G:=L78_m2 G P
     by_cases hh:inside H⊆A G <;> by_cases hw:inside P⊆A G <;>
       by_cases ht:C (A G) <;> simp only [hfi,hpr,hsub,g,hh,hw,ht,true_and,
         false_and,if_true,if_false,mul_zero]
     simp [A]
   _=_:=by
     rw [L78_m11 p V hv g,show (∏ e∈V,p e)=
       (∏ e∈inside H,p e)*(∏ e∈W,p e) from prod_union hdis,
       sum_filter]
     congr 1
     apply sum_congr rfl
     intro G _
     have hx:A G∪V=(A G∪W)∪inside H:=by
       unfold V
       rw [union_comm (inside H),union_assoc]
     change likelihood p G*g (A G∪V)=
       if C (A G∪W) then likelihood p G*w ((A G∪W)∪inside H) else 0
     rw [hx]
     by_cases h:C (A G∪W) <;> simp only [g,hc,h,if_true,if_false,mul_zero]
lemma L78_m13 (he:(fibers b H).Nonempty) (p:Block n→ℝ):
   (∑ G∈fibers b H,likelihood p G)=
     (∏ e∈inside H,p e)*avoidMass b H ∅ p:=by
 simpa [proper,inside,avoidMass] using
   L78_m12 he p ∅ (fun _=>(1:ℝ))
lemma L78_m14 (R:Block n) (H:Fam n) (x:ℝ):
   let t (e:Block n):=if e∈free H R then x else 0
   let p (e:Block n):=exp (t e)/(1+exp (t e))
   ∃ C:ℝ,0<C∧∀ G:Graph n,
     likelihood p G=C*exp (x*num (free H R) (indep G)):=by
 intro t p
 let D:=pairs (univ:Block n)
 let d (e:Block n):=1/(1+exp (t e))
 refine ⟨∏ e∈D,d e,prod_pos (fun e _=>by unfold d; positivity),?_⟩
 intro G
 have hs:free H R⊆D:=by
   intro e he
   exact mem_powersetCard.mpr ⟨subset_univ _,
     (mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2⟩
 have ht:(∑ e∈D,if indep G e then t e else 0)=
     x*num (free H R) (indep G):=by
   have hf:D.filter (fun e=>e∈free H R)=free H R:=by
     ext e
     exact mem_filter.trans ⟨fun h=>h.2,fun h=>⟨hs h,h⟩⟩
   rw [L7,mul_sum]
   conv_rhs=>rw [← hf,sum_filter]
   apply sum_congr rfl
   intro e _
   by_cases h:indep G e <;> simp [h,t]
 rw [← ht,Real.exp_sum,← prod_mul_distrib]
 apply prod_congr rfl
 intro e _
 have hp:0<1+exp (t e):=by positivity
 by_cases h:indep G e
 · simp only [if_pos h,p,d]
   ring
 · simp only [if_neg h,p,d,Real.exp_zero,mul_one]
   field_simp
   ring
lemma L78_m15 (he:(fibers b H).Nonempty) (P:Fam n) (R:Block n) (x:ℝ)
   (w:Fam n→ℝ):
   let t (e:Block n):=if e∈free H R then x else 0
   let p (e:Block n):=exp (t e)/(1+exp (t e))
   let W:=inside P\inside H
   let X (G:Graph n):=exp (x*num (free H R) (indep G))
   av (fibers b H) (fun G=>X G *
     (if proper G P then w (absent G univ) else 0))=
     av (fibers b H) X*(∏ e∈W,p e) *
       (∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
         likelihood p G*w ((absent G univ∪W)∪inside H)) /
         avoidMass b H ∅ p:=by
 intro t p W X
 let s:=fibers b H
 let Z (G:Graph n):=if proper G P then w (absent G univ) else 0
 let B:=∏ e∈inside H,p e
 let U:=∏ e∈W,p e
 let Q:=∑ G∈allG n with (∀ V∈tests b H,¬ free H V⊆(absent G univ∪W)),
         likelihood p G*w ((absent G univ∪W)∪inside H)
 obtain ⟨C,hc,hh⟩:=L78_m14 R H x
 have hp (G:Graph n):likelihood p G=C*X G:=hh G
 have h₁:C*(∑ G∈s,X G*Z G)=(B*U)*Q:=by
   rw [mul_sum]
   refine Eq.trans ?_ (L78_m12 he p P w)
   apply sum_congr rfl
   intro G _
   rw [hp,mul_assoc]
 have h₂:C*(∑ G∈s,X G)=B*avoidMass b H ∅ p:=by
   rw [mul_sum]
   refine Eq.trans ?_ (L78_m13 he p)
   exact sum_congr rfl fun G _=>(hp G).symm
 have huv:avoidMass b H ∅ p≠0:=by
   intro hzero
   have hpos:0<C*∑ G∈s,X G:=
     mul_pos hc (sum_pos (fun _ _=>Real.exp_pos _) he)
   rw [h₂,hzero,mul_zero] at hpos
   exact (lt_irrefl _ hpos)
 change (∑ G∈s,X G*Z G)/(s.card:ℝ)=
   (∑ G∈s,X G)/(s.card:ℝ)*U*Q/avoidMass b H ∅ p
 apply (eq_div_iff huv).mpr
 apply mul_left_cancel₀ hc.ne'
 calc
   _=C*(∑ G∈s,X G*Z G)*avoidMass b H ∅ p/s.card:=by ring
   _=C*(∑ G∈s,X G)*U*Q/s.card:=by rw [h₁,h₂]; ring
   _=_:=by ring
lemma L78_m16 (hp:capOK H P) (b:ℕ):
   partWeight b H P=
     exp (Ipair H P*log 2 - ∑ e∈inside P\inside H,penalty b H e):=by
 unfold partWeight Ipair
 rw [if_pos hp,prod_ite,filter_mem_eq_inter,
   filter_notMem_eq_sdiff,prod_const,Real.exp_sub,Real.exp_nat_mul,
   Real.exp_log (by norm_num:(0:ℝ)<2)]
 have he:inside H∩inside P=inside P∩inside H:=by
   ext
   simp [and_comm]
 rw [he,← Real.exp_sum,sum_neg_distrib,Real.exp_neg]
 ring
lemma L78_m17 {c:ℕ} (hp:P∈shapes R K c r):
   (disj P∧unionV P=R∧P.card=K∧∀ U∈P,1≤U.card∧U.card≤c)∧
   ∀ i∈Icc 1 c,(P.filter fun U=>U.card=i).card=r i:=by
 simpa only [shapes,bins,mem_filter,mem_univ,true_and] using hp
lemma L78_m18 {c:ℕ} (hp:P∈shapes R K c r):
   ((inside P).card:ℝ)=edgesIn c r:=by
 have hp:=L78_m17 hp
 obtain ⟨⟨hd,_,_,hu⟩,hr⟩:=hp
 have hd':(P:Set (Block n)).PairwiseDisjoint pairs:=by
   intro U hU V hV hne
   apply disjoint_left.mpr
   intro e he hf
   obtain ⟨h₁,h₂⟩:=mem_powersetCard.mp he
   obtain ⟨v,hv⟩:=card_pos.mp (show 0<e.card by omega)
   exact disjoint_left.mp (hd hU hV hne) (h₁ hv)
     ((mem_powersetCard.mp hf).1 hv)
 have hu' (U:Block n) (hU:U∈P):U.card∈Icc 1 c:=
   mem_Icc.mpr (hu U hU)
 unfold inside edgesIn
 rw [card_biUnion hd',Nat.cast_sum,
   ← sum_fiberwise_of_maps_to hu' (fun U=>((pairs U).card:ℝ))]
 apply sum_congr rfl
 intro i hi
 calc
   _=∑ _U∈P with _U.card=i,d i:=by
     apply sum_congr rfl
     intro U hU
     rw [pairs,card_powersetCard,(mem_filter.mp hU).2]
     rfl
   _=_:=by rw [sum_const,hr i hi]; simp
lemma L78_m19 {c:ℕ} (hp:P∈shapes R K c r)
   (H:Fam n):
   ((inside P\inside H).card:ℝ)+Ipair H P=edgesIn c r∧
   inside P\inside H⊆free H R:=by
 have hh:=L78_m17 hp
 have hu:=hh.1.2.1
 constructor
 · have hs:=card_sdiff_add_card_inter (inside P) (inside H)
   have hc:inside H∩inside P=inside P∩inside H:=by
     ext
     simp [and_comm]
   rw [Ipair,hc,← Nat.cast_add,hs,L78_m18 hp]
 · intro e he
   obtain ⟨hi,hn⟩:=Finset.mem_sdiff.mp he
   obtain ⟨U,hU,he'⟩:=mem_biUnion.mp hi
   obtain ⟨hs,hc⟩:=mem_powersetCard.mp he'
   refine Finset.mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,hn⟩
   rw [← hu]
   exact fun _ hv=>mem_biUnion.mpr ⟨U,hU,hs hv⟩
lemma L78_m20 (ht:bitTilt b H) (R:Block n) {x:ℝ} (hx:|x|≤L n^6/n):
   |log (av (fibers b H) (fun G=>exp (x*num (free H R) (indep G)))) -
     (x*(∑ e∈free H R,(1+bias b H e)/2) +
       (free H R).card*x^2/8)|≤eps n/100:=by
 let D:=free H univ
 let t (e:Block n):=if e∈free H R then x else 0
 have hs:free H R⊆D:=by
   intro e he
   obtain ⟨hp,hn⟩:=Finset.mem_sdiff.mp he
   exact Finset.mem_sdiff.mpr ⟨mem_powersetCard.mpr
     ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩,hn⟩
 have hf:D.filter (fun e=>e∈free H R)=free H R:=by
   ext e
   exact mem_filter.trans ⟨fun h=>h.2,fun h=>⟨hs h,h⟩⟩
 have h₁ (G:Graph n):(∑ e∈D,if indep G e then t e else 0)=
     x*num (free H R) (indep G):=by
   rw [L7,mul_sum]
   conv_rhs=>rw [← hf,sum_filter]
   apply sum_congr rfl
   intro e _
   by_cases h:indep G e <;> simp [h,t]
 have h₂:(∑ e∈D,(t e*(1+bias b H e)/2+(t e)^2/8))=
     x*(∑ e∈free H R,(1+bias b H e)/2)+(free H R).card*x^2/8:=by
   calc
     _=∑ e∈D with e∈free H R,(x*((1+bias b H e)/2)+x^2/8):=by
       rw [sum_filter]
       apply sum_congr rfl
       intro e _
       by_cases h:e∈free H R <;> simp [t,h]
       ring
     _=_:=by
       rw [hf,sum_add_distrib,← mul_sum,sum_const]
       simp
       ring
 have hh:=ht.2 t (by
   intro e _
   by_cases h:e∈free H R
   · simpa [t,h] using hx
   · simp only [t,if_neg h]
     simpa using (le_trans (abs_nonneg x) hx))
 change |log (av (fibers b H) (fun G=>
   exp (∑ e∈D,if indep G e then t e else 0))) -
   (∑ e∈D,(t e*(1+bias b H e)/2+(t e)^2/8))|≤eps n/100 at hh
 simp only [h₁,h₂] at hh
 exact hh
lemma L78_m21 (x:ℝ):
   |exp x/(1+exp x) - 1/2|≤|x|:=by
 have hx:0<1+exp x:=by positivity
 have h₁:=Real.add_one_le_exp x
 have h₂:=Real.add_one_le_exp (-x)
 rw [Real.exp_neg] at h₂
 have h₃:(-x+1)*exp x≤1:=by
   have h:=mul_le_mul_of_nonneg_right h₂ (Real.exp_pos x).le
   simpa [(Real.exp_pos x).ne'] using h
 obtain ⟨hl,hu⟩:=abs_le.mp (show |x|≤|x| from le_rfl)
 rw [abs_le]
 constructor
 · have hh:1/2 - |x|≤exp x/(1+exp x):=by
     rw [le_div_iff₀ hx]
     nlinarith [abs_nonneg x,Real.exp_pos x]
   linarith
 · have hh:exp x/(1+exp x)≤1/2+|x|:=by
     rw [div_le_iff₀ hx]
     nlinarith [abs_nonneg x,Real.exp_pos x]
   linarith
lemma L78_m22 (x:ℝ) (hx:|x|≤1):
   |log (exp x/(1+exp x)) - (-log 2+x/2)|≤x^2:=by
 let s:=exp (x/2)
 have hs:0< s:=Real.exp_pos _
 have he:exp x=s*s:=by
   unfold s
   rw [← Real.exp_add]
   congr 1
   ring
 have hlog:log (exp x/(1+exp x))=
     -log 2+x/2 - log ((1+s*s)/(2*s)):=by
   rw [Real.log_div (Real.exp_pos x).ne' (by positivity),Real.log_exp,
     Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) hs.ne',
     show log s=x/2 from Real.log_exp _,he]
   ring
 have hu:0<(1+s*s)/(2*s):=by positivity
 have hlo:1≤(1+s*s)/(2*s):=by
   rw [le_div_iff₀ (by positivity)]
   nlinarith [sq_nonneg (s-1)]
 have hup:(1+s*s)/(2*s)≤x^2+1:=by
   have h₁:x/2+1≤ s:=Real.add_one_le_exp _
   have h₂:=Real.add_one_le_exp (-(x/2))
   rw [Real.exp_neg] at h₂
   have h₃:(-(x/2)+1)*s≤1:=by
     have h:=mul_le_mul_of_nonneg_right h₂ hs.le
     change (-(x/2)+1)*s≤ s⁻¹*s at h
     simpa [hs.ne'] using h
   have ha:-|x|≤x∧x≤|x|:=abs_le.mp le_rfl
   have hw:|s-1|≤|x|:=by
     rw [abs_le]
     constructor
     · linarith [abs_nonneg x]
     · have h:=mul_le_mul_of_nonneg_right ha.2 hs.le
       have hss:s≤2:=by linarith [mul_le_mul_of_nonneg_right hx hs.le]
       linarith [mul_le_mul_of_nonneg_left hss (abs_nonneg x)]
   have hw':(s-1)^2≤x^2:=by
     have h:=sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
     simpa using h
   have hl:1≤2*s:=by linarith
   rw [div_le_iff₀ (by positivity)]
   nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg x)]
 rw [hlog,abs_le]
 constructor <;> linarith [Real.log_nonneg hlo,Real.log_le_sub_one_of_pos hu]
lemma L78_m23 (he:(fibers b H).Nonempty) (P:Fam n) (R:Block n)
   (x:ℝ) (w:Fam n→ℝ) (hw:inside P\inside H⊆free H R):
   let t (e:Block n):=if e∈free H R then x else 0
   let p (e:Block n):=exp (t e)/(1+exp (t e))
   let W:=inside P\inside H
   let X (G:Graph n):=exp (x*num (free H R) (indep G))
   let J:=(∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
         likelihood p G*w ((absent G univ∪W)∪inside H))/avoidMass b H W p
   0<ratioAvoid b H W p→
   av (fibers b H) (fun G=>X G *
     (if proper G P then w (absent G univ) else 0))=
     av (fibers b H) X*(exp x/(1+exp x))^W.card *
       ratioAvoid b H W p*J:=by
 intro t p W X J hr
 have non:avoidMass b H W p≠0:=by
   intro hz
   simp [ratioAvoid,hz] at hr
 have hpr:(∏ e∈W,p e)=(exp x/(1+exp x))^W.card:=by
   rw [← prod_const]
   apply prod_congr rfl
   intro e he'
   simp [p,t,hw he']
 rw [L78_m15 he P R x w]
 dsimp only [J,ratioAvoid]
 rw [hpr]
 field_simp
 ring
lemma L78_m24 (R:Block n) (H:Fam n) (c:ℕ) (G:Graph n):
   num (clean c H R) (indep G)=
     num (clean c H R) (fun U=>pairs U⊆absent G univ):=by
 have he:indep G=(fun U=>pairs U⊆absent G univ):=
   funext fun U=>propext (L78_m1 G U)
 rw [he]
lemma L78_m25 (he:(fibers b H).Nonempty) (P:Fam n) (R:Block n)
   (q h:ℝ) (l:ℕ) (Z:ℝ) (hw:inside P\inside H⊆free H R):
   let x:=(l:ℝ)*h
   let a:=(l:ℝ)*q
   let t (e:Block n):=if e∈free H R then x else 0
   let p (e:Block n):=exp (t e)/(1+exp (t e))
   let W:=inside P\inside H
   let X (G:Graph n):=exp (x*num (free H R) (indep G))
   let A:=(clean (b-1) H R).card/pwr (Nat.choose (b-1) 2)
   let m:=∑ e∈free H R,(1+bias b H e)/2
   let w (S:Fam n):=exp (-a*num (clean (b-1) H R) (fun U=>pairs U⊆S))
   let J:=(∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
         likelihood p G*w ((absent G univ∪W)∪inside H))/avoidMass b H W p
   0<ratioAvoid b H W p→
   av (fibers b H) (fun G=>if proper G P then (domainTilt b H R q h G)^l/Z else 0)=
     av (fibers b H) X*(exp x/(1+exp x))^W.card *
       ratioAvoid b H W p*J *
         exp (-x*m+a*A - a*centerB b H R)/Z:=by
 intro x a t p W X A m w J hr
 let Q:=exp (-x*m+a*A - a*centerB b H R)
 have htilt (G:Graph n):
     (domainTilt b H R q h G)^l=X G*w (absent G univ)*Q:=by
   unfold domainTilt
   dsimp only
   rw [← Real.exp_nat_mul,L78_m24]
   unfold X w Q
   rw [← Real.exp_add,← Real.exp_add]
   congr 1
   unfold x a m A
   ring
 rw [← L78_m23 he P R x w hw hr]
 let F (G:Graph n):=X G*(if proper G P then w (absent G univ) else 0)
 calc
   _=av (fibers b H) (fun G=>F G*Q/Z):=by
     unfold av
     congr 1
     apply sum_congr rfl
     intro G _
     by_cases h':proper G P <;> simp [h',F,htilt]
   _=av (fibers b H) F*Q/Z:=by
     unfold av
     rw [← sum_div,← sum_mul]
     ring
lemma L78_m26 (H W:Fam n) (R:Block n) (b:ℕ) (p:Block n→ℝ)
   (hr:0<ratioAvoid b H W p):
   let w (S:Fam n):=exp (-(0:ℝ)*num (clean (b-1) H R) (fun U=>pairs U⊆S))
   (∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
         likelihood p G*w ((absent G univ∪W)∪inside H)) /
     avoidMass b H W p=1:=by
 have non:avoidMass b H W p≠0:=by
   intro hz
   simp [ratioAvoid,hz] at hr
 simpa [avoidMass] using div_self non
lemma L78_m27 (N V f B q h t I W z E S A C m d₁ d₂ d₃ d₄:ℝ)
   (hn:0<N) (hv:0<V) (hw:W+I=f)
   (hh:h=2*(t - f/N)) (hq:q*B=q^2*V):
   let x:=z*h
   let a:=z*q
   (x*m+x^2*N/8+d₁)+W*(-log 2+x/2)+d₂+(-S-E+d₃) +
     (-a*B-a*A+a^2*V/2-z*t*(W+x*N/2)+a*C+(z*t)^2*N/2+d₄) +
     (-x*m+a*A-a*C)=
   (-f*log 2-f^2/(2*N)-B^2/(2*V)-E)+(I*log 2-S) +
     ((z-1)^2/2*(f^2/N+q^2*V)+z*f*I/N+(B^2/V-q^2*V)/2 +
       (d₁+d₂+d₃+d₄)):=by
 dsimp only
 rw [hh,show W=f-I by linarith,show -(z*q)*B=-z*(q^2*V) by rw [← hq]; ring]
 field_simp
 ring
lemma L78_m28 {n:ℕ} {Z T d:ℝ} (ht:0≤T)
   (hz:Z=T*exp d) (hd:|d|≤eps n/4):
   |Z-T|≤eps n/2*T:=by
 have he:0≤eps n:=div_nonneg (L11 n) (by norm_num)
 have hs:eps n≤1/10000:=by
   unfold eps
   have h:err n≤1/100:=min_le_left _ _
   linarith
 have hl:1 - eps n/4≤exp d:=by linarith [(abs_le.mp hd).1,Real.add_one_le_exp d]
 have hu:exp d≤1+eps n/2:=by
   refine (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans ?_
   refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
   rw [div_le_iff₀ (by linarith)]
   nlinarith
 rw [hz,abs_le]
 constructor
 · nlinarith [mul_le_mul_of_nonneg_left hl ht]
 · nlinarith [mul_le_mul_of_nonneg_left hu ht]
lemma L78_m29 {n:ℕ} {Z₁ Z₂ T U d₁ d₂:ℝ}
   (ht:0≤T)
   (h₁:Z₁=T*exp d₁)
   (h₂:Z₂=T*exp (U/2+d₂))
   (hd₁:|d₁|≤eps n/4) (hd₂:|d₂|≤eps n/4)
   (hu:U/2+eps n/4≤powN n (19/100)):
   |Z₁-T|≤eps n/2*T∧Z₂≤exp (powN n (19/100))*T:=by
 refine ⟨L78_m28 ht h₁ hd₁,?_⟩
 rw [h₂,mul_comm T]
 apply mul_le_mul_of_nonneg_right _ ht
 apply Real.exp_le_exp.mpr
 linarith [(abs_le.mp hd₂).2]
lemma L78_m30 (p:Block n→ℝ) (hf:Forcing b H M K r)
   (h:∀ e,|p e - 1/2|≤(L n)^6/n) (hp:Legal b H M K r P):
   let W:=inside P\inside H
   let E:=(r (b-1):ℝ)*n/pwr (b-1)
   let S:=∑ e∈W,penalty b H e
   0<ratioAvoid b H W p∧
     |log (ratioAvoid b H W p) - (-S-E)|≤eps n/100:=by
 intro W E S
 obtain ⟨hl,hu,_⟩:=hf p h P hp
 have hpos:=lt_of_lt_of_le (Real.exp_pos _) hl
 refine ⟨hpos,?_⟩
 change exp (-S-E-eps n/100)≤ratioAvoid b H W p at hl
 change ratioAvoid b H W p≤exp (-S-E+eps n/100) at hu
 have hx:0<ratioAvoid b H W p:=hpos
 rw [← Real.exp_log hx,Real.exp_le_exp] at hl hu
 rw [abs_le]
 constructor <;> linarith
lemma L78_m31 (N V f B q h t I z E S A C m X U J Y Z ε d₄:ℝ) (w:ℕ)
   (hn:0<N) (hv:0<V) (hw:(w:ℝ)+I=f)
   (hh:h=2*(t - f/N)) (hq:q*B=q^2*V):
   let x:=z*h
   let a:=z*q
   let R:=exp (-f*log 2-f^2/(2*N)-B^2/(2*V)-E) *
     exp (I*log 2-S)/Z
   |x|≤1→0<X→0<U→
   |log X - (x*m+x^2*N/8)|≤ε/20→
   |log U - (-S-E)|≤ε/100→
   J=exp (-a*B-a*A+a^2*V/2-z*t*((w:ℝ)+x*N/2)+a*C+(z*t)^2*N/2+d₄)→
   |d₄|≤ε/20→
   Y=X*(exp x/(1+exp x))^w*U*J *
     exp (-x*m+a*A-a*C)/Z→
   (w:ℝ)*x^2≤ε/20→
   |z*f*I/N|≤ε/25→|(B^2/V-q^2*V)/2|≤ε/25→
   ∃ d:ℝ,|d|≤ε/4∧Y=R*exp ((z-1)^2/2*(f^2/N+q^2*V)+d):=by
 intro x a R hx hX hU hv₁ hv₃ hj hv₄ hY hb hu₁ hu₂
 let p:=exp x/(1+exp x)
 let d₁:=log X - (x*m+x^2*N/8)
 let d₂:=(w:ℝ)*(log p - (-log 2+x/2))
 let d₃:=log U - (-S-E)
 have hv₂:|d₂|≤ε/20:=by
   unfold d₂
   rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤w)]
   exact (mul_le_mul_of_nonneg_left (L78_m22 x hx) (by positivity)).trans hb
 have h₁:|d₁|≤ε/20:=hv₁
 have h₃:|d₃|≤ε/100:=hv₃
 let d:=z*f*I/N+(B^2/V-q^2*V)/2+(d₁+d₂+d₃+d₄)
 refine ⟨d,?_,?_⟩
 · unfold d
   rw [abs_le] at h₁ hv₂ h₃ hv₄ hu₁ hu₂ ⊢
   constructor <;> linarith only [h₁,hv₂,h₃,hv₄,hu₁,hu₂]
 have hp:0<p:=by unfold p; positivity
 have hx₁:X=exp (x*m+x^2*N/8+d₁):=by
   rw [show x*m+x^2*N/8+d₁=log X by unfold d₁; rw [add_comm,sub_add_cancel],Real.exp_log hX]
 have hx₂:p^w=exp ((w:ℝ)*(-log 2+x/2)+d₂):=by
   rw [show (w:ℝ)*(-log 2+x/2)+d₂=(w:ℝ)*log p by unfold d₂; rw [mul_sub,add_comm,sub_add_cancel],
     Real.exp_nat_mul,Real.exp_log hp]
 have hx₃:U=exp (-S-E+d₃):=by
   rw [show -S-E+d₃=log U by unfold d₃; rw [add_comm,sub_add_cancel],Real.exp_log hU]
 have e:=L78_m27 N V f B q h t I w z E S A C m d₁ d₂ d₃ d₄ hn hv hw hh hq
 rw [hY,hx₁,hx₂,hx₃,hj]
 unfold R
 rw [div_mul_eq_mul_div]
 simp only [← Real.exp_add]
 congr 2
 unfold d x a
 dsimp only at e
 simp only [add_assoc] at e ⊢
 exact e
lemma L78_m32 (he:(fibers b H).Nonempty) (ht:bitTilt b H) (R:Block n)
   {x N:ℝ} (hx:|x|≤L n^6/n)
   (hs:|x^2*(N - (free H R).card)|≤eps n/4):
   let X:=av (fibers b H) (fun G=>exp (x*num (free H R) (indep G)))
   0<X∧|log X -
     (x*(∑ e∈free H R,(1+bias b H e)/2)+x^2*N/8)|≤eps n/20:=by
 intro X
 have he':0<((fibers b H).card:ℝ):=by exact_mod_cast card_pos.mpr he
 refine ⟨div_pos (sum_pos (fun _ _=>Real.exp_pos _) he) he',?_⟩
 have h:=L78_m20 ht R hx
 unfold X
 rw [abs_le] at hs h ⊢
 constructor <;> linarith only [hs,h]
lemma L78_m33 (hf:Forcing b H M K r)
   (hp:Legal b H M K r P) (R:Block n) {x:ℝ} (hx:|x|≤L n^6/n):
   let W:=inside P\inside H
   let E:=(r (b-1):ℝ)*n/pwr (b-1)
   let S:=∑ e∈W,penalty b H e
   let t (e:Block n):=if e∈free H R then x else 0
   let p (e:Block n):=exp (t e)/(1+exp (t e))
   0<ratioAvoid b H W p∧
     |log (ratioAvoid b H W p) - (-S-E)|≤eps n/100:=by
 intro W E S t p
 refine L78_m30 p hf ?_ hp
 intro e
 apply (L78_m21 (t e)).trans
 unfold t
 split
 · exact hx
 · simpa using (le_trans (abs_nonneg x) hx)
lemma L78_m34 {i:Item n} (hi:i∈(denseTrial b k y H M K r).C):
   (leftV i.1).card=M∧i.2∈shapes (leftV i.1) K (b-1) r∧admB b H i.2:=by
 have hi':i∈tokens (retained b k y H M K) K (b-1) r (admB b H):=hi
 simp only [tokens,retained,mem_filter,mem_univ,true_and] at hi'
 exact ⟨hi'.1.2.1,hi'.2⟩
lemma L78_m35 (n m:ℕ) (h:2^m≤n):(m:ℝ)≤L n:=by
 have hr:(2:ℝ)^m≤(n:ℝ):=by exact_mod_cast h
 have hh:=Real.log_le_log (by positivity) hr
 rw [Real.log_pow] at hh
 exact (le_div_iff₀ (Real.log_pos (by norm_num):0<log 2)).mpr hh
lemma L78_m36 (hn:cutoff≤n):
   10^12≤L n∧(10:ℝ)^12≤n:=by
 have step (u:ℕ):u≤2^u:=Nat.le_of_lt Nat.lt_two_pow_self
 have hk (u:ℕ):u≤2^(2^(2^u)):=
   (step u).trans ((step _).trans (step _))
 have large (s:ℕ) (hs:40≤ s) (Hn:(fun m:ℕ=>2^m)^[5] s≤n):
     10^12≤L n∧(10:ℝ)^12≤n:=by
   have hm:2^(2^s)≤n:=(hk (2^(2^s))).trans Hn
   have h₀:(10:ℕ)^12≤2^s:=by
     exact le_trans (by norm_num:(10:ℕ)^12≤2^40) (Nat.pow_le_pow_right (by norm_num) hs)
   constructor
   · exact le_trans (by exact_mod_cast h₀:(10:ℝ)^12≤((2^s:ℕ):ℝ))
       (L78_m35 n _ hm)
   · exact_mod_cast h₀.trans ((step _).trans hm)
 exact large 10000 (by norm_num) hn
lemma L78_m37 (hn:cutoff≤n):1≤(n:ℝ):=by linarith only [(L78_m36 hn).2]
lemma L78_m38 (hn:cutoff≤n):0<(n:ℝ):=by linarith only [(L78_m36 hn).2]
lemma L78_m39 {u:ℝ} (hu:10^12≤u):
   log u≤u/1000000+54:=by
 have hp:0<u:=by linarith
 have h:=Real.log_le_sub_one_of_pos (show 0<u/10^6 by positivity)
 rw [Real.log_div hp.ne' (by positivity),Real.log_pow] at h
 push_cast at h
 linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
lemma L78_m40 (n:ℕ):log (n:ℝ)=L n*log 2:=
 (div_mul_cancel₀ _ (Real.log_pos (by norm_num:(1:ℝ)<2)).ne').symm
lemma L78_m41 (hn:cutoff≤n):
   L n^50≤powN n (1/1000):=by
 obtain ⟨hl,hN⟩:=L78_m36 hn
 have hp:0<(n:ℝ):=L78_m38 hn
 have hl':0<L n:=by linarith
 unfold powN
 rw [← Real.log_le_log_iff (by positivity) (by positivity),
   Real.log_pow,Real.log_rpow hp]
 have hh:=L78_m40 n
 rw [hh]
 push_cast
 linarith [L78_m39 hl,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hl'.le]
lemma L78_m42 (hn:cutoff≤n) (h:Dense n b y):
   1≤b∧(b:ℝ)≤2*L n∧powN n (1999/1000)≤pwr (b-1):=by
 obtain ⟨hl,hN⟩:=L78_m36 hn
 have hp:0<(n:ℝ):=by linarith
 have h2:=Real.log_two_gt_d9
 have h2':=Real.log_two_lt_d9
 have h2p:0<log 2:=by linarith
 have hlog:=Real.log_le_log (by norm_num:(0:ℝ)<10^12) hl
 rw [Real.log_pow] at hlog
 have hll:2≤log (L n)/log 2:=by
   rw [le_div_iff₀ h2p]
   push_cast at hlog
   linarith [Real.log_le_log zero_lt_two (by norm_num:(2:ℝ)≤10)]
 have hu:log (L n)/log 2≤L n/10000:=by
   rw [div_le_iff₀ h2p]
   linarith [L78_m39 hl,mul_le_mul_of_nonneg_left h2.le (show 0≤L n by linarith)]
 have he:=abs_le.mp h.1
 unfold g at he
 rw [mul_div_assoc] at he
 have hb:1≤b:=by
   have:(1:ℝ)≤b:=by linarith
   exact_mod_cast this
 refine ⟨hb,by linarith,?_⟩
 unfold powN pwr
 rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hp,
   Real.log_pow,Nat.cast_sub hb,Nat.cast_one]
 have hh:=L78_m40 n
 rw [hh,← mul_assoc]
 apply mul_le_mul_of_nonneg_right _ h2p.le
 linarith
lemma L78_m43 {M n c:ℕ} {v:ℝ} (hv:0≤v)
   (h:v*n+c≤(M:ℝ)) (hm:M≤n):
   v^c*(Nat.choose n c:ℝ)≤(Nat.choose M c:ℝ):=by
 induction c with
 | zero=>simp
 | succ c ih=>
   rw [Nat.cast_succ] at h
   have hc:c≤M:=by
     have:(c:ℝ)≤M:=by linarith [mul_nonneg hv (Nat.cast_nonneg (α:=ℝ) n)]
     exact_mod_cast this
   have hcn:=hc.trans hm
   have hh:=ih (by linarith)
   have hc' (m:ℕ) (hm':c≤ m):
       (Nat.choose m (c+1):ℝ)*((c:ℝ)+1)=(Nat.choose m c:ℝ)*(m-(c:ℝ)):=by
     rw [← Nat.cast_sub hm']
     exact_mod_cast Nat.choose_succ_right_eq m c
   apply le_of_mul_le_mul_right _ (by positivity:(0:ℝ)<(c:ℝ)+1)
   rw [mul_assoc,hc' n hcn,hc' M hc,pow_succ]
   have hr:v*((n:ℝ)-c)≤(M:ℝ)-c:=by
     linarith [mul_nonneg hv (Nat.cast_nonneg (α:=ℝ) c)]
   have hn':0≤(n:ℝ)-c:=by exact sub_nonneg.mpr (by exact_mod_cast hcn)
   calc
     _=(v^c*(Nat.choose n c:ℝ))*(v*((n:ℝ)-c)):=by ring
     _≤_:=mul_le_mul hh hr (mul_nonneg hv hn') (by positivity)
lemma L78_m44 (n c:ℕ):
   pwr c*nu n (c+1)≤(n:ℝ)*nu n c:=by
 have hd:d (c+1)=d c+c:=by
   unfold d
   rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,add_comm]
 have hc:(Nat.choose n (c+1):ℝ)≤(n:ℝ)*Nat.choose n c:=by
   have hh:Nat.choose n (c+1)≤n*Nat.choose n c:=by
     calc
       _≤Nat.choose n (c+1)*(c+1):=by nlinarith
       _=Nat.choose n c*(n-c):=Nat.choose_succ_right_eq n c
       _≤_:=by rw [mul_comm]; gcongr; omega
   exact_mod_cast hh
 unfold nu pwr
 rw [hd,show -(d c+(c:ℝ))=-d c+-(c:ℝ) by ring,
   Real.rpow_add zero_lt_two,Real.rpow_neg zero_le_two (c:ℝ),
   Real.rpow_natCast]
 calc
   _=(Nat.choose n (c+1):ℝ)*(2:ℝ)^(-d c):=by field_simp
   _≤_:=by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
lemma L78_m45 (hm:margin y):
   let v:=1-pad y-1/100000
   1/2≤v∧v≤1∧
     -(lam y+1/1000)*log 2≤2*log v:=by
 intro v
 obtain ⟨hr,hp,hl,_⟩:=hm
 have hv:1/2≤v:=by unfold v; linarith
 have hw:v≤1:=by unfold v pad; linarith
 have hv':0<v:=by linarith
 have hp':0<1-pad y:=by linarith
 have h₂:=Real.log_two_gt_d9
 have hh:=(div_lt_iff₀ (by linarith:0<log 2)).mp hl
 have hd:=Real.log_le_sub_one_of_pos (div_pos hp' hv')
 rw [Real.log_div hp'.ne' hv'.ne'] at hd
 have hd':(1-pad y)/v≤1+1/50000:=by
   rw [div_le_iff₀ hv']
   unfold v
   linarith
 exact ⟨hv,hw,by linarith⟩
lemma L78_m46 (hn:cutoff≤n) (h:Dense n b y) (hm:margin y):
   let v:=1-pad y-1/100000
   powN n (-(lam y+1/1000))≤v^(b-1):=by
 intro v
 obtain ⟨h₁,h₂,h₃⟩:=L78_m45 hm
 have hv:0<v:=by
   change 1/2≤v at h₁
   linarith
 have hL:=(L78_m36 hn).1
 have hp:=L78_m38 hn
 have hb:=L78_m42 hn h
 unfold powN
 rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hp,
   Real.log_pow,Nat.cast_sub hb.1,Nat.cast_one]
 have hh:=L78_m40 n
 rw [hh]
 calc
   _=L n*(-(lam y+1/1000)*log 2):=by ring
   _≤L n*(2*log v):=
     mul_le_mul_of_nonneg_left h₃ (by linarith)
   _≤_:=by
     rw [← mul_assoc]
     have hv':log v≤0:=Real.log_nonpos hv.le h₂
     exact mul_le_mul_of_nonpos_right (by linarith [hb.2.1]) hv'
lemma L78_m47 (n:ℕ) (x:ℝ):0≤powN n x:=Real.rpow_nonneg (Nat.cast_nonneg _) _
lemma L78_m48 (hn:cutoff≤n) (h:Dense n b y) (hm:margin y)
   (hp:(1-pad y)*n≤(M:ℝ)) (hu:M≤n):
   powN n (1998/1000+y-lam y)≤nu M (b-1):=by
 let v:=1-pad y-1/100000
 have hv:0≤v:=le_trans (by norm_num) (L78_m45 hm).1
 obtain ⟨hL,hN⟩:=L78_m36 hn
 have hn₁:1≤(n:ℝ):=by linarith
 have hn₀:0<(n:ℝ):=by linarith
 obtain ⟨hb,hb',hc⟩:=L78_m42 hn h
 have hs:v*n+((b-1:ℕ):ℝ)≤(M:ℝ):=by
   have hr:L n^50≤(n:ℝ):=by
     apply (L78_m41 hn).trans
     conv_rhs=>rw [← Real.rpow_one (n:ℝ)]
     exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
   have hl':L n^2≤L n^50:=
     pow_le_pow_right₀ (by linarith) (by norm_num)
   have:200000*L n≤(n:ℝ):=by nlinarith only [hL,hl'.trans hr]
   rw [Nat.cast_sub hb,Nat.cast_one]
   unfold v
   linarith
 have hmk:v^(b-1)*nu n (b-1)≤nu M (b-1):=by
   unfold nu
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (L78_m43 hv hs hu) (by positivity)
 have hh:=L78_m44 n (b-1)
 rw [Nat.sub_add_cancel hb,h.2.1] at hh
 apply le_of_mul_le_mul_left _ hn₀
 calc
   _=powN n (-(lam y+1/1000))*(powN n (1999/1000)*powN n (1+y)):=by
     unfold powN
     rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀]
     conv_lhs=>lhs; rw [← Real.rpow_one (n:ℝ)]
     rw [← Real.rpow_add hn₀]
     congr 1
     ring
   _≤v^(b-1)*(pwr (b-1)*powN n (1+y)):=by
     exact mul_le_mul (L78_m46 hn h hm)
       (mul_le_mul_of_nonneg_right hc (by unfold powN; positivity))
       (by unfold powN; positivity) (by positivity)
   _≤v^(b-1)*((n:ℝ)*nu n (b-1)):=
     mul_le_mul_of_nonneg_left hh (by positivity)
   _=(n:ℝ)*(v^(b-1)*nu n (b-1)):=by ring
   _≤_:=mul_le_mul_of_nonneg_left hmk hn₀.le
lemma L78_m49 (hn:cutoff≤n) (h:Dense n b y) (hm:margin y)
   (u:Batch n b k y H M K r):
   powN n (182/100)≤nu M (b-1)∧
   (46/100<y→powN n (201/100)≤nu M (b-1)):=by
 obtain ⟨P,hP⟩:=u.ne
 simp only [retained,chosen,packs,mem_filter] at hP
 have hp:(1-pad y)*n≤(M:ℝ):=by
   have hs:=hP.1.1.2.2
   have hc:(leftV P).card+(unionV P).card=n:=by
     rw [leftV,card_sdiff_of_subset (subset_univ _),card_univ,
       Fintype.card_fin]
     exact Nat.sub_add_cancel (by simpa using card_le_univ (unionV P))
   rw [hP.2.1] at hc
   have hr:(M:ℝ)+(unionV P).card=(n:ℝ):=by exact_mod_cast hc
   linarith
 have hh:=L78_m48 hn h hm hp u.params.2.1
 have hn₁:1≤(n:ℝ):=L78_m37 hn
 constructor
 · apply le_trans _ hh
   exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hm.2.2.2.1])
 intro hy
 apply le_trans _ hh
 have ht:lam y≤442/1000:=by
   unfold lam row
   split_ifs <;> norm_num
 exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [ht,hy])
lemma L78_m50 (hn:cutoff≤n) {x y:ℝ} (hxy:x≤y):
   powN n x≤powN n y:=
 Real.rpow_le_rpow_of_exponent_le (L78_m37 hn) hxy
lemma L78_m51 (hn:cutoff≤n) (x y:ℝ):
   powN n x*powN n y=powN n (x+y):=
 (Real.rpow_add (L78_m38 hn) x y).symm
lemma L78_m52 (hn:cutoff≤n) (i:ℕ) (hi:i≤50):
   L n^i≤powN n (1/1000):=
 le_trans (pow_le_pow_right₀ (by linarith [(L78_m36 hn).1]) hi) (L78_m41 hn)
lemma L78_m53 (hn:cutoff≤n):
   powN n (-1/100)≤eps n/100:=by
 have hl:=(L78_m36 hn).1
 have hp:=L78_m38 hn
 have hh:=L78_m40 n
 have hL:100≤log (n:ℝ):=by
   rw [hh]
   nlinarith only [hl,Real.log_two_gt_d9]
 have hL':log (n:ℝ)≤L n:=by
   rw [hh]
   nlinarith only [hl,Real.log_two_lt_d9]
 have hlog:0<log (n:ℝ):=by linarith
 have hmin:err n=1/log (n:ℝ):=by
   unfold err
   apply min_eq_right
   rw [div_le_iff₀ hlog]
   linarith
 have hs:(10000:ℝ)*log (n:ℝ)≤powN n (1/100):=by
   apply le_trans _ (L78_m50 hn (by norm_num:(1:ℝ)/1000≤1/100))
   apply le_trans _ (L78_m52 hn 2 (by norm_num))
   nlinarith only [hl,hL']
 unfold eps
 rw [hmin,show (-1:ℝ)/100=-(1/100) by ring]
 unfold powN at hs ⊢
 rw [Real.rpow_neg hp.le]
 field_simp
 linarith
lemma L78_m54 (i:ℕ):
   d i*2=(i:ℝ)*((i:ℝ)-1)∧0≤d i∧d i≤(i:ℝ)^2:=by
 have hh:d i*2=(i:ℝ)*((i:ℝ)-1):=by
   by_cases hi:i=0
   · simp [hi,d]
   have h:1≤ i:=by omega
   have hs:=Nat.choose_succ_right_eq i 1
   rw [Nat.choose_one_right] at hs
   unfold d
   rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub h]
   exact_mod_cast hs
 refine ⟨hh,by unfold d; positivity,?_⟩
 nlinarith [Nat.cast_nonneg (α:=ℝ) i]
lemma L78_m55 (hn:cutoff≤n) (u:Batch n b k y H M K r):
   (n:ℝ)^2/4≤d M∧0<d M:=by
 have hm:(85:ℝ)*n≤100*(M:ℝ):=by exact_mod_cast u.params.1
 have hp:=L78_m38 hn
 have hl:(n:ℝ)*8/10≤(M:ℝ)-1:=by linarith [(L78_m36 hn).2]
 have hh:(n:ℝ)^2/4≤d M:=by
   have h:=mul_le_mul (show (n:ℝ)*8/10≤M by linarith) hl
     (by positivity) (Nat.cast_nonneg (α:=ℝ) M)
   nlinarith only [h,(L78_m54 M).1]
 exact ⟨hh,lt_of_lt_of_le (by positivity) hh⟩
lemma L78_m56 (hn:cutoff≤n) (h:Dense n b y):2<b-1:=by
 by_contra hh
 have hb:b-1≤2:=by omega
 have h₁:pwr (b-1)≤(2:ℝ)^2:=pow_le_pow_right₀ (by norm_num) hb
 have hx:=(L78_m50 hn (by norm_num:(1:ℝ)≤1999/1000)).trans
   ((L78_m42 hn h).2.2.trans h₁)
 rw [powN,Real.rpow_one] at hx
 linarith [(L78_m36 hn).2]
lemma L78_m57 (hn:cutoff≤n) (h:Dense n b y) {i:ℕ} (hi:i≤b):
   d i≤4*L n^2:=by
 apply (L78_m54 i).2.2.trans
 have h':=(Nat.cast_le.mpr hi).trans (L78_m42 hn h).2.1
 exact (pow_le_pow_left₀ (Nat.cast_nonneg i) h' 2).trans (le_of_eq (by ring))
lemma L78_m58 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r):
   (r (b-1):ℝ)≤n∧d (b-1)≤4*L n^2∧
   0≤edgesIn (b-1) r∧edgesIn (b-1) r≤(n:ℝ)*(4*L n^2):=by
 let c:=b-1
 have hc:1≤c:=le_trans (by norm_num:1≤2) (L78_m56 hn h).le
 have hs:=u.prof.1.1
 have ht:=u.prof.1.2.1
 have hk:K≤n:=by
   apply le_trans _ u.params.2.1
   rw [← hs,← ht]
   apply sum_le_sum
   intro i hi
   have h':=(mem_Icc.mp hi).1
   exact Nat.le_mul_of_pos_left _ h'
 have hb:r c≤n:=by
   apply le_trans _ hk
   rw [← hs]
   exact single_le_sum (fun i _=>Nat.zero_le (r i))
     (mem_Icc.mpr ⟨hc,le_rfl⟩)
 have hd (i:ℕ) (hi:i≤c):d i≤4*L n^2:=by
   exact L78_m57 hn h (hi.trans (Nat.sub_le _ _))
 refine ⟨by exact_mod_cast hb,hd c le_rfl,
   sum_nonneg (fun i _=>mul_nonneg (by positivity) (L78_m54 i).2.1),?_⟩
 calc
   _≤∑ i∈Icc 1 c,(r i:ℝ)*(4*L n^2):=by
     exact sum_le_sum fun i hi=>
       mul_le_mul_of_nonneg_left (hd i (mem_Icc.mp hi).2) (by positivity)
   _≤_:=by
     rw [← sum_mul,← Nat.cast_sum,hs]
     exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
lemma L78_m59 (hn:cutoff≤n):8*L n^2≤powN n (1/1000):=by
 apply le_trans _ (L78_m52 hn 3 (by norm_num))
 rw [pow_succ' (L n) 2,pow_two]
 exact mul_le_mul_of_nonneg_right (by linarith only [(L78_m36 hn).1]) (mul_self_nonneg _)
lemma L78_m60 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r):
   ((inside H).card:ℝ)≤powN n (152/100):=by
 have hc:(inside H).card≤∑ _U∈H,b.choose 2:=by
   refine le_trans card_biUnion_le ?_
   apply sum_le_sum
   intro U hU
   obtain ⟨G,hG⟩:=u.he
   simp only [fibers,fiber,mem_filter,mem_univ,true_and] at hG
   rw [← hG] at hU
   simp only [family,mem_filter,mem_univ,true_and] at hU
   rw [pairs,card_powersetCard,hU.1]
 have hh:((inside H).card:ℝ)≤H.card*d b:=by
   rw [sum_const] at hc
   simp at hc
   unfold d
   exact_mod_cast hc
 have hd:d b≤powN n (1/1000):=by
   apply (L78_m57 hn h le_rfl).trans
   exact (mul_le_mul_of_nonneg_right (by norm_num:(4:ℝ)≤8) (sq_nonneg _)).trans
     (L78_m59 hn)
 refine hh.trans ((mul_le_mul u.hg.1.2.1 hd (L78_m54 b).2.1
   (L78_m47 _ _)).trans ?_)
 rw [L78_m51 hn]
 exact L78_m50 hn (by linarith [h.2.2.2])
lemma L78_m61 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) (hR:R.card=M):
   |d M - (free H R).card|≤powN n (152/100):=by
 have hh:((free H R).card:ℝ)+(pairs R∩inside H).card=d M:=by
   rw [free,← Nat.cast_add,card_sdiff_add_card_inter,
     pairs,card_powersetCard,hR]
   rfl
 have he:d M - (free H R).card=((pairs R∩inside H).card:ℝ):=by linarith
 rw [he,abs_of_nonneg (by positivity)]
 exact le_trans (Nat.cast_le.mpr (card_le_card
   (fun _ ha=>(mem_inter.mp ha).2))) (L78_m60 hn h u)
lemma L78_m62 (hn:cutoff≤n):
   L n^6/(n:ℝ)≤powN n (-99/100)∧powN n (-99/100)≤1:=by
 have hn₀:=L78_m38 hn
 constructor
 · rw [div_le_iff₀ hn₀]
   have hh:powN n 1=(n:ℝ):=Real.rpow_one _
   conv_rhs=>rhs; rw [← hh]
   rw [L78_m51 hn]
   exact le_trans (L78_m52 hn 6 (by norm_num)) (L78_m50 hn (by norm_num))
 · exact le_trans (L78_m50 hn (by norm_num:(-99:ℝ)/100≤0)) (Real.rpow_zero _).le
lemma L78_m63 (hn:cutoff≤n) {X Y:ℝ}
   (hx:|X|≤L n^6/n) (hy:|Y|≤powN n (152/100)):
   |X^2*Y|≤eps n/100:=by
 rw [abs_mul,abs_of_nonneg (sq_nonneg X)]
 have hx':=hx.trans (L78_m62 hn).1
 have hx₂:=sq_le_sq' (abs_le.mp hx').1 (abs_le.mp hx').2
 refine le_trans (mul_le_mul hx₂ hy (abs_nonneg _) (sq_nonneg _)) ?_
 rw [pow_two,L78_m51 hn,L78_m51 hn]
 exact le_trans (L78_m50 hn (by norm_num)) (L78_m53 hn)
lemma L78_m64 (hn:cutoff≤n) {f N z a:ℝ}
   (hf:0≤f) (hf':f≤(n:ℝ)*(4*L n^2))
   (hN:(n:ℝ)^2/4≤N) (hz:0≤z) (hz':z≤2)
   (ha:0≤a) (ha':a≤(n:ℝ)*(4*L n^2)):
   |z*(2*(a-f)/N)|≤L n^6/n∧
   |z*f/N|≤L n^6/n:=by
 have hl:=(L78_m36 hn).1
 have hp:=L78_m38 hn
 have hn':0<N:=lt_of_lt_of_le (by positivity) hN
 have hs:64*L n^2≤L n^6:=by
   have h₁:64≤L n^4:=by
     apply le_trans (show (64:ℝ)≤4^4 by norm_num)
     exact pow_le_pow_left₀ (by norm_num) (by linarith) _
   rw [show L n^6=L n^4*L n^2 by ring]
   exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
 have ub:4*((n:ℝ)*(4*L n^2))/N≤L n^6/n:=by
   rw [div_le_div_iff₀ hn' hp]
   refine le_trans ?_ (mul_le_mul hs hN (by positivity) (by positivity))
   exact le_of_eq (by ring)
 constructor
 · rw [← mul_div_assoc,abs_div,abs_of_nonneg hn'.le]
   apply le_trans _ ub
   apply div_le_div_of_nonneg_right _ hn'.le
   rw [abs_mul,abs_of_nonneg hz,abs_mul,abs_of_nonneg zero_le_two]
   have ht:|a-f|≤(n:ℝ)*(4*L n^2):=by
     rw [abs_le]
     constructor <;> linarith
   linarith [mul_le_mul_of_nonneg_right hz' (abs_nonneg (a-f))]
 · rw [abs_of_nonneg (by positivity:0≤z*f/N)]
   apply le_trans _ ub
   exact div_le_div_of_nonneg_right
     (mul_le_mul (by linarith) hf' hf (by norm_num)) hn'.le
lemma L78_m65 (hn:cutoff≤n) {a:ℝ} (ha:a≤1024):
   a≤powN n (1/1000):=by
 apply le_trans _ (L78_m52 hn 1 (by norm_num))
 rw [pow_one]
 linarith only [(L78_m36 hn).1,ha]
lemma L78_m66 (hn:cutoff≤n) {N V f B q:ℝ}
   (hN:(n:ℝ)^2/4≤N) (hf:0≤f) (hf':f≤(n:ℝ)*(4*L n^2))
   (hb:0≤B) (hb':B≤n) (hv:powN n (182/100)≤V)
   (hq:q=0∨q=B/V):
   (f^2/N+q^2*V)/2+eps n/4≤powN n (19/100):=by
 have hp:=L78_m38 hn
 have hl:=(L78_m36 hn).1
 have hN':0<N:=lt_of_lt_of_le (by positivity) hN
 have hv':0<V:=lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hv
 have h₁:f^2/N≤powN n (18/100):=by
   apply le_trans _ (L78_m50 hn (by norm_num:(1:ℝ)/1000≤18/100))
   apply le_trans _ (L78_m52 hn 5 (by norm_num))
   rw [div_le_iff₀ hN']
   have h₀:64*L n^4≤L n^5:=by
     nlinarith only [mul_le_mul_of_nonneg_right (show 64≤L n by linarith) (by positivity:0≤L n^4)]
   apply le_trans (pow_le_pow_left₀ hf hf' 2)
   exact le_trans (le_of_eq (by ring:((n:ℝ)*(4*L n^2))^2=
     (64*L n^4)*((n:ℝ)^2/4))) (mul_le_mul h₀ hN (by positivity) (by positivity))
 have h₂:q^2*V≤powN n (18/100):=by
   rcases hq with hq | hq
   · rw [hq]
     simp
     unfold powN
     positivity
   rw [hq,show (B/V)^2*V=B^2/V by field_simp,div_le_iff₀ hv']
   apply le_trans (pow_le_pow_left₀ hb hb' 2)
   apply le_trans _ (mul_le_mul_of_nonneg_left hv (L78_m47 _ _))
   rw [L78_m51 hn,show (18:ℝ)/100+182/100=2 by norm_num]
   exact (Real.rpow_two _).symm.le
 have h₃:1≤powN n (18/100):=
   le_trans (Real.rpow_zero (n:ℝ)).symm.le (L78_m50 hn (by norm_num))
 have he:eps n≤1:=by
   unfold eps
   have:err n≤1/100:=min_le_left _ _
   linarith
 have h₂':2≤powN n (1/100):=(L78_m65 hn (by norm_num:(2:ℝ)≤1024)).trans
   (L78_m50 hn (by norm_num))
 have hw:=mul_le_mul_of_nonneg_right h₂' (show 0≤powN n (18/100) by linarith)
 rw [L78_m51 hn,show (1:ℝ)/100+18/100=19/100 by norm_num] at hw
 linarith
lemma L78_m67 (hn:cutoff≤n) {V B:ℝ}
   (hb:0≤B) (hb':B≤n) (hv:powN n (182/100)≤V)
   (hu:46/100<y→powN n (201/100)≤V):
   let q:=if y≤46/100 then B/V else 0
   |(B^2/V-q^2*V)/2|≤eps n/25:=by
 intro q
 have he:0≤eps n:=div_nonneg (L11 n) (by norm_num)
 have hp:=L78_m38 hn
 have hv':0<V:=lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hv
 unfold q
 split
 · rw [show (B/V)^2*V=B^2/V by field_simp]
   simp
   positivity
 next hy=>
   have ht:B^2/V≤powN n (-1/100):=by
     rw [div_le_iff₀ hv']
     apply le_trans (pow_le_pow_left₀ hb hb' 2)
     apply le_trans _ (mul_le_mul_of_nonneg_left (hu (lt_of_not_ge hy))
       (L78_m47 _ _))
     rw [L78_m51 hn,show (-1:ℝ)/100+201/100=2 by norm_num]
     exact (Real.rpow_two _).symm.le
   rw [abs_le]
   constructor <;> linarith [L78_m53 hn,show 0≤B^2/V by positivity]
lemma L78_m68 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r):
   ((inside P\inside H).card:ℝ)≤powN n (1001/1000)∧
     2*d (b-1)≤powN n (1/1000):=by
 have hh:=L78_m59 hn
 obtain ⟨_,hd,_,hf⟩:=L78_m58 hn h u
 refine ⟨?_,by linarith⟩
 have hw:=(L78_m19 hp H).1
 have hi:0≤Ipair H P:=by unfold Ipair; positivity
 apply le_trans (show ((inside P\inside H).card:ℝ)≤n*(4*L n^2) by linarith)
 apply le_trans (mul_le_mul_of_nonneg_left (show 4*L n^2≤powN n (1/1000) by
   linarith [sq_nonneg (L n)]) (Nat.cast_nonneg (α:=ℝ) n))
 have heq:(n:ℝ)=powN n 1:=(Real.rpow_one _).symm
 rw [heq,L78_m51 hn]
 exact L78_m50 hn (by norm_num)
lemma L78_m69 (hn:cutoff≤n) (h:Dense n b y) (hm:margin y)
   (u:Batch n b k y H M K r) (i:Item n) (hi:i∈(denseTrial b k y H M K r).C)
   (l:ℕ) (hl:l=1∨l=2):
   let R:=leftV i.1
   let W:=inside i.2\inside H
   let N:=d M
   let c:=b-1
   let V:=nu M c
   let f:=edgesIn c r
   let B:ℝ:=r c
   let q:=if y≤46/100 then B/V else 0
   let h:=2*(q*V*d c-f)/N
   let z:ℝ:=l
   let x:=z*h
   |x|≤1∧|x|≤(L n)^6/n∧
     |x^2*(N - (free H R).card)|≤eps n/4∧
     (W.card:ℝ)*x^2≤eps n/20∧
     |z*f*Ipair H i.2/N|≤eps n/25:=by
 intro R W N c V f B q h' z x
 obtain ⟨hM,hP,had⟩:=L78_m34 hi
 have hp:=L78_m38 hn
 have hL:=(L78_m36 hn).1
 have he:0≤eps n:=div_nonneg (L11 n) (by norm_num)
 have hb:0≤B:=by unfold B; positivity
 have hv:0<V:=lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) (L78_m49 hn h hm u).1
 obtain ⟨hb',hd,hf,hf'⟩:=L78_m58 hn h u
 have hq:0≤q*V∧q*V≤n:=by
   unfold q
   split
   · rw [div_mul_cancel₀ _ hv.ne']
     exact ⟨hb,hb'⟩
   · rw [zero_mul]
     exact ⟨le_rfl,hp.le⟩
 have ha:=mul_nonneg hq.1 (L78_m54 c).2.1
 have ha':=mul_le_mul hq.2 hd (L78_m54 c).2.1 hp.le
 have hz:0≤z:=by unfold z; positivity
 have hz':z≤2:=by unfold z; rcases hl with rfl|rfl <;> norm_num
 have hh:=L78_m64 hn hf hf' (L78_m55 hn u).1 hz hz' ha ha'
 have hx:|x|≤L n^6/n:=hh.1
 have hI:0≤Ipair H i.2:=by unfold Ipair; positivity
 have hW:(W.card:ℝ)≤powN n (152/100):=
   (L78_m68 hn h u hP).1.trans (L78_m50 hn (by norm_num))
 refine ⟨hx.trans ((L78_m62 hn).1.trans (L78_m62 hn).2),hx,?_,?_,?_⟩
 · exact (L78_m63 hn hx (L78_m61 hn h u hM)).trans (by linarith)
 · have hh':=L78_m63 hn hx (Y:=(W.card:ℝ)) (by
     rw [abs_of_nonneg (by positivity)]
     exact hW)
   exact le_trans (le_trans (by rw [mul_comm]; exact le_abs_self _) hh') (by linarith)
 · have h₁:|z*f/N|≤powN n (-99/100):=hh.2.trans (L78_m62 hn).1
   rw [← div_mul_eq_mul_div,abs_mul,abs_of_nonneg hI]
   apply le_trans (mul_le_mul h₁ had.2.1 hI (L78_m47 _ _))
   rw [L78_m51 hn]
   apply le_trans _ (show powN n (-1/100)≤eps n/25 from (L78_m53 hn).trans (by linarith))
   exact L78_m50 hn (by norm_num)
lemma L78_m70 (hn:cutoff≤n) (h:Dense n b y) (hm:margin y)
   (u:Batch n b k y H M K r) (ht:bitTilt b H) (ha:Normal b H M K r)
   (hf:Forcing b H M K r):
   let N:=d M
   let c:=b-1
   let V:=nu M c
   let f:=edgesIn c r
   let B:ℝ:=r c
   let q:=if y≤46/100 then B/V else 0
   let t:=q*V*d c/N
   let h:=2*(q*V*d c-f)/N
   (q≠0→∀ i∈(denseTrial b k y H M K r).C,∀ l:ℕ,l=1∨l=2→
     let R:=leftV i.1
     let W:=inside i.2\inside H
     let z:ℝ:=l
     let x:=z*h
     let a:=z*q
     let p (e:Block n):=
       let v:=if e∈free H R then x else 0
       exp v/(1+exp v)
     let A:=(clean c H R).card/pwr (Nat.choose c 2)
     let w (S:Fam n):=exp (-a*num (clean c H R) (fun U=>pairs U⊆S))
     let J:=(∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
           likelihood p G*w ((absent G univ∪W)∪inside H))/avoidMass b H W p
     ∃ δ:ℝ,|δ|≤eps n/20∧
       J=exp (-a*B-a*A+a^2*V/2-z*t*((W.card:ℝ)+x*N/2) +
         a*centerB b H R+(z*t)^2*N/2+δ))→
   Singles b k y H M K r:=by
 intro N c V f B q t h' hmark
 obtain ⟨hb,_,hf₀,hf'⟩:=L78_m58 hn h u
 obtain ⟨hv,hu⟩:=L78_m49 hn h hm u
 have hp:=L78_m38 hn
 have hb₀:0≤B:=by unfold B; positivity
 have hq:q=0∨q=B/V:=by unfold q; split <;> simp
 have hN:=L78_m55 hn u
 let T:=denseTrial b k y H M K r
 have hgap:=L78_m67 hn hb₀ hb hv hu
 have hhU:=L78_m66 hn hN.1 hf₀ hf' hb₀ hb hv hq
 have hv':0<V:=lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hv
 intro i hi
 obtain ⟨hM,hP,had⟩:=L78_m34 hi
 let R:=leftV i.1
 let W:=inside i.2\inside H
 let E:=B*n/pwr c
 let S:=∑ e∈W,penalty b H e
 let Z:=normalizer b H K r R
 have hraw:T.raw i=
     exp (-f*log 2-f^2/(2*N)-B^2/(2*V)-E) *
       exp (Ipair H i.2*log 2-S)/Z:=by
   change exp (-f*log 2-f^2/(2*N)-B^2/(2*V)-E)*partWeight b H i.2/Z=_
   rw [L78_m16 had.1 b]
 have hpos:0≤T.raw i:=by
   rw [hraw]
   exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (ha R hM).1.le
 have hpair (l:ℕ) (hl:l=1∨l=2):
     ∃ δ:ℝ,|δ|≤eps n/4∧
       av (fibers b H) (fun G=>plainTerm b y H M K r i G l)=
         T.raw i*exp (((l:ℝ)-1)^2/2*(f^2/N+q^2*V)+δ):=by
   obtain ⟨hx,hxl,hmiss,hw,hiw⟩:=L78_m69 hn h hm u i hi l hl
   let z:ℝ:=l
   let x:=z*h'
   let a:=z*q
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let A:=(clean c H R).card/pwr (Nat.choose c 2)
   let w (S:Fam n):=exp (-a*num (clean c H R) (fun U=>pairs U⊆S))
   let J:=(∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
         likelihood p G*w ((absent G univ∪W)∪inside H))/avoidMass b H W p
   have hp:Legal b H M K r i.2:=⟨had,R,hM,hP⟩
   let m:=∑ e∈free H R,(1+bias b H e)/2
   let X:=av (fibers b H) (fun G=>exp (x*num (free H R) (indep G)))
   let U:=ratioAvoid b H W p
   let Y:=av (fibers b H) (fun G=>plainTerm b y H M K r i G l)
   have hq:q*B=q^2*V:=by
     unfold q
     split
     · field_simp
     · ring
   have hh:h'=2*(t - f/N):=by unfold h' t; ring
   have hw':=L78_m19 hP H
   have hX:=L78_m32 u.he ht R hxl hmiss
   have hU:=L78_m33 hf hp R hxl
   have hJ:∃ δ:ℝ,|δ|≤eps n/20∧
       J=exp (-a*B-a*A+a^2*V/2-z*t*((W.card:ℝ)+x*N/2) +
         a*centerB b H R+(z*t)^2*N/2+δ):=by
     by_cases hz:q=0
     · refine ⟨0,?_,?_⟩
       · have heps:=L11 n
         unfold eps
         rw [abs_of_nonneg (by norm_num:(0:ℝ)≤0)]
         linarith
       · have h₀:a=0:=by simp [a,hz]
         have h₁:t=0:=by simp [t,hz]
         have hj:=L78_m26 H W R b p hU.1
         unfold J w
         rw [h₀,h₁]
         simpa [c] using hj
     exact hmark hz i hi l hl
   obtain ⟨δ,hδ,hj⟩:=hJ
   have hY:Y=X*(exp x/(1+exp x))^W.card*U*J *
       exp (-x*m+a*A-a*centerB b H R)/Z:=
     L78_m25 u.he i.2 R q h' l Z hw'.2 hU.1
   rw [hraw]
   exact L78_m31 N V f B q h' t (Ipair H i.2) z E S A (centerB b H R)
     m X U J Y Z (eps n) δ W.card hN.2 hv' hw'.1 hh hq hx hX.1 hU.1 hX.2 hU.2 hj hδ hY hw hiw hgap
 obtain ⟨d₁,hd₁,h₁⟩:=hpair 1 (.inl rfl)
 obtain ⟨d₂,hd₂,h₂⟩:=hpair 2 (.inr rfl)
 have hh₁:av (fibers b H) (fun G=>plainTerm b y H M K r i G 1)=
     T.raw i*exp d₁:=by simpa using h₁
 have hh₂:av (fibers b H) (fun G=>plainTerm b y H M K r i G 2)=
     T.raw i*exp ((f^2/N+q^2*V)/2+d₂):=by
   rw [h₂]
   push_cast
   congr 2
   ring
 exact L78_m29 hpos hh₁ hh₂ hd₁ hd₂ hhU
lemma L78_m71 {v p:ℝ} (hv:0≤v) (hp:v≤p) (hs:p≤1/2):
   |log (1-v)+v|≤2*p^2:=by
 have h:0<1-v:=by linarith
 have hl:=Real.log_le_sub_one_of_pos (one_div_pos.mpr h)
 rw [one_div,Real.log_inv] at hl
 have hb:(1-v)⁻¹≤v+2*v^2+1:=by
   rw [← one_div,div_le_iff₀ h]
   nlinarith [mul_le_mul_of_nonneg_right (hp.trans hs) (sq_nonneg v)]
 rw [abs_le]
 constructor <;> nlinarith [Real.log_le_sub_one_of_pos h]
lemma L78_m72 {α:Type} [Fintype α] (p:α→ℝ)
   (hp:∀ e,0≤p e∧p e<1) (Q:Finset α→Prop):
   0≤probBits p Q:=by
 apply sum_nonneg
 intro R _
 exact mul_nonneg (prod_nonneg (fun e _=>(hp e).1))
   (prod_nonneg (fun e _=>sub_nonneg.mpr (hp e).2.le))
lemma L78_m73 {α:Type} [Fintype α] (p:α→ℝ)
   (Q:Finset α→Prop) (U:Finset α):
   probBits p (fun R=>U⊆R∧Q R)+probBits p (fun R=>¬U⊆R∧Q R)=
     probBits p Q:=by
 unfold probBits
 rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
 apply sum_congr rfl
 intro R _
 by_cases h:U⊆R <;> simp [h]
lemma L78_m74 {C A B p:ℝ} (hc:0<C) (ha:0≤A) (he:A+B=C)
   (hs:p≤1/2) (hl:A/C≤p):
   0<B∧|log B - log C+A/C|≤2*p^2:=by
 have ht:=L78_m71 (div_nonneg ha hc.le) hl hs
 have h₃:0<1-A/C:=by linarith only [hs,hl]
 have hx:B=(1-A/C)*C:=by
   rw [sub_mul,one_mul,div_mul_cancel₀ _ hc.ne',← he,add_sub_cancel_left]
 refine ⟨hx.symm ▸ mul_pos h₃ hc,?_⟩
 rwa [hx,Real.log_mul h₃.ne' hc.ne',add_sub_cancel_right]
lemma L78_m75 {C A B p r t:ℝ} (hc:0<C) (ha:0≤A) (he:A+B=C)
   (hs:p≤1/2) (hl:0≤p-A/C) (hd:|p-A/C-r|≤t):
   0<B∧|log B - log C+p - r|≤2*p^2+t:=by
 obtain ⟨hb,ht⟩:=L78_m74 hc ha he hs (sub_nonneg.mp hl)
 refine ⟨hb,?_⟩
 rw [abs_le] at hd ht ⊢
 constructor <;> linarith only [hd,ht]
lemma L78_m76 {α:Type} [Fintype α] [DecidableEq α] (D J:Finset α)
   (hdis:Disjoint D J) (p:α→ℝ) (u:ℝ) (T:α→Finset α→Prop)
   (g:Finset α→ℝ):
   let q (i:α):=if i∈J then u else p i
   (∑ S:Finset α,(allOn q S*(∏ i∈univ\S,(1-q i))) *
     (if ∀ j∈J,¬(j∈S∧T j (S∩D)) then g (S∩D) else 0))=
   ∑ S:Finset α,(allOn p S*(∏ i∈univ\S,(1-p i))) *
     (g (S∩D)*∏ j∈J,if T j (S∩D) then 1-u else 1):=by
 induction J using Finset.induction_on generalizing g with
 | empty=>simp
 | @insert e J hn ih=>
   intro q
   have hne:e∉D:=fun h=>disjoint_left.mp hdis h (by simp)
   have hd:Disjoint D J:=disjoint_left.mpr fun i hi hj=>
     disjoint_left.mp hdis hi (mem_insert_of_mem hj)
   let q' (i:α):=if i∈J then u else p i
   let g' (A:Finset α):=g A*(if T e A then 1-u else 1)
   let F (S:Finset α):=
     if ∀ j∈insert e J,¬(j∈S∧T j (S∩D)) then g (S∩D) else 0
   let G (S:Finset α):=
     if ∀ j∈J,¬(j∈S∧T j (S∩D)) then g' (S∩D) else 0
   have he (i:α) (hi:i≠e):q i=q' i:=by simp [q,q',hi]
   have hfg (S:Finset α):
       q e*F (insert e S)+(1-q e)*F (S.erase e)=
         q' e*G (insert e S)+(1-q' e)*G (S.erase e):=by
     have hi:insert e S∩D=S∩D:=by
       ext i
       by_cases h:i=e <;> simp [h,hne]
     have hr:S.erase e∩D=S∩D:=by
       ext i
       by_cases h:i=e <;> simp [h,hne]
     let A (S':Finset α):=∀ j∈J,¬(j∈S'∧T j (S∩D))
     have hai:A (insert e S)↔A S:=by
       constructor
       · exact fun h j hj hs=>h j hj ⟨mem_insert_of_mem hs.1,hs.2⟩
       intro h j hj hs
       have hj':j≠e:=by intro hh; subst j; exact hn hj
       exact h j hj ⟨(mem_insert.mp hs.1).resolve_left hj',hs.2⟩
     have har:A (S.erase e)↔A S:=by
       constructor
       · intro h j hj hs
         have hj':j≠e:=by intro hh; subst j; exact hn hj
         exact h j hj ⟨mem_erase.mpr ⟨hj',hs.1⟩,hs.2⟩
       exact fun h j hj hs=>h j hj ⟨(mem_erase.mp hs.1).2,hs.2⟩
     have hfi:F (insert e S)=if ¬ T e (S∩D)∧A S then g (S∩D) else 0:=by
       unfold F
       rw [hi]
       have hiff:(∀ j∈insert e J,¬ (j∈insert e S∧T j (S∩D)))↔
           ¬T e (S∩D)∧A S:=by
         rw [← hai]
         simp [A]
       simp only [hiff]
     have hfr:F (S.erase e)=if A S then g (S∩D) else 0:=by
       unfold F
       rw [hr]
       have hiff:(∀ j∈insert e J,¬ (j∈S.erase e∧T j (S∩D)))↔A S:=by
         rw [← har]
         simp [A]
       simp only [hiff]
     have hgi:G (insert e S)=if A S then g' (S∩D) else 0:=by
       unfold G
       rw [hi]
       by_cases h:A S
       · rw [if_pos (hai.mpr h),if_pos h]
       · rw [if_neg (fun ha=>h (hai.mp ha)),if_neg h]
     have hgr:G (S.erase e)=if A S then g' (S∩D) else 0:=by
       unfold G
       rw [hr]
       by_cases h:A S
       · rw [if_pos (har.mpr h),if_pos h]
       · rw [if_neg (fun ha=>h (har.mp ha)),if_neg h]
     rw [hfi,hfr,hgi,hgr,show q e=u by simp [q]]
     by_cases ht:T e (S∩D) <;> by_cases ha:A S <;> simp [ht,ha,g'] <;> ring
   refine (L78_m9 q' q e he F G hfg).trans ?_
   refine (ih hd g').trans ?_
   apply sum_congr rfl
   intro S _
   unfold g'
   rw [prod_insert hn,mul_assoc (g _)]
lemma L78_m77 (p:Block n→ℝ) (J:Fam n)
   (hd:Disjoint (pairs (univ:Block n)) J) (u:ℝ)
   (T:Block n→Fam n→Prop) (g:Fam n→ℝ):
   let D:=pairs (univ:Block n)
   let q (e:Block n):=if e∈J then u else if e∈D then p e else 0
   (∑ S:Fam n,(allOn q S*(∏ i∈univ\S,(1-q i))) *
     (if ∀ j∈J,¬(j∈S∧T j (S∩D)) then g (S∩D) else 0))=
   ∑ G∈allG n,likelihood p G *
     (g (absent G univ)*∏ j∈J,
       if T j (absent G univ) then 1-u else 1):=by
 intro D q
 let w (S:Fam n):=g (S∩D)*∏ j∈J,if T j (S∩D) then 1-u else 1
 refine (L78_m76 D J hd (fun e=>if e∈D then p e else 0) u T g).trans ?_
 refine (L78_m8 p w).symm.trans ?_
 apply sum_congr rfl
 intro G _
 have hh:absent G univ∩D=absent G univ:=by
   ext e
   exact mem_inter.trans ⟨fun h=>h.1,fun h=>⟨h,(mem_filter.mp h).1⟩⟩
 unfold w
 rw [hh]
lemma L78_m78 (c:ℕ) (hc:2<c) (H:Fam n) (R:Block n):
   Disjoint (pairs (univ:Block n)) (clean c H R):=by
 apply disjoint_left.mpr
 intro U he hu
 have h₁:=(mem_powersetCard.mp he).2
 have h₂:=(mem_powersetCard.mp (mem_filter.mp hu).1).2
 omega
lemma L78_m79 (J:Fam n) (P:Block n→Prop) (a:ℝ):
   (∏ U∈J,if P U then 1-(1-exp (-a)) else 1)=exp (-a*num J P):=by
 rw [L7,mul_sum,Real.exp_sum]
 apply prod_congr rfl
 intro U _
 by_cases h:P U <;> simp [h]
lemma L78_m80 {α:Type} [Fintype α] [DecidableEq α] (q:α→ℝ)
   (Q:Finset α→Prop):
   probBits q Q=∑ S:Finset α,
     (allOn q S*(∏ e∈univ\S,(1-q e)))*(if Q S then 1 else 0):=by
 unfold probBits
 rw [sum_filter]
 apply sum_congr rfl
 intro S _
 by_cases h:Q S
 · simp only [h,if_true,mul_one]
   congr 1
   apply prod_congr _ fun _ _=>rfl
   ext
   simp
 · simp [h]
lemma L78_m81 (b c:ℕ) (hc:2<c) (H W:Fam n) (R:Block n)
   (p:Block n→ℝ) (a:ℝ):
   let D:=pairs (univ:Block n)
   let J:=clean c H R
   let q (e:Block n):=if e∈J then 1-exp (-a) else if e∈D then p e else 0
   let C (S:Fam n):=∀ U∈tests b H,¬ free H U⊆(S∪W)
   let T (j:Block n) (S:Fam n):=pairs j⊆(S∪W)∪inside H
   let w (S:Fam n):=exp (-a*num J (fun U=>pairs U⊆S))
   probBits q (fun S=>C (S∩D)∧∀ j∈J,¬(j∈S∧T j (S∩D)))=
     ∑ G∈allG n with C (absent G univ),
       likelihood p G*w ((absent G univ∪W)∪inside H):=by
 intro D J q C T w
 let g (S:Fam n):=if C S then (1:ℝ) else 0
 have h:=L78_m77 p J (L78_m78 c hc H R) (1-exp (-a)) T g
 rw [L78_m80,sum_filter]
 refine Eq.trans ?_ (h.trans ?_)
 · apply sum_congr rfl
   intro S _
   dsimp only [g,q,D]
   congr 1
   split_ifs <;> first | rfl | tauto
 · apply sum_congr rfl
   intro G _
   have ht:=L78_m79 J (fun j=>T j (absent G univ)) a
   rw [ht]
   by_cases he:C (absent G univ) <;> simp [g,he,T,w]
lemma L78_m82 (b c:ℕ) (hc:2<c) (H W:Fam n) (R:Block n)
   (p:Block n→ℝ) (a:ℝ):
   let D:=pairs (univ:Block n)
   let J:=clean c H R
   let q (e:Block n):=if e∈J then 1-exp (-a) else if e∈D then p e else 0
   let C (S:Fam n):=∀ U∈tests b H,¬ free H U⊆(S∪W)
   probBits q (fun S=>C (S∩D))=avoidMass b H W p:=by
 intro D J q C
 let g (S:Fam n):=if C S then (1:ℝ) else 0
 have h:=L78_m77 p J (L78_m78 c hc H R) (1-exp (-a)) (fun _ _=>False) g
 rw [L78_m80,avoidMass,sum_filter]
 refine Eq.trans ?_ (h.trans ?_)
 · apply sum_congr rfl
   intro S _
   simp [g,q,D,J]
 · apply sum_congr rfl
   intro G _
   change _=if C (absent G univ) then likelihood p G else 0
   by_cases he:C (absent G univ) <;> simp [g,he]
lemma L78_m83 (U:Block n) (W:Fam n) (S:Fam n):
   pairs U⊆(S∩pairs (univ:Block n))∪W↔pairs U\W⊆S:=by
 constructor
 · intro h e he
   obtain ⟨h₁,h₂⟩:=Finset.mem_sdiff.mp he
   exact (mem_inter.mp ((mem_union.mp (h h₁)).resolve_right h₂)).1
 · intro h e he
   by_cases hW:e∈W
   · exact mem_union.mpr (.inr hW)
   exact mem_union.mpr (.inl (mem_inter.mpr
     ⟨h (Finset.mem_sdiff.mpr ⟨he,hW⟩),mem_powersetCard.mpr
       ⟨subset_univ _,(mem_powersetCard.mp he).2⟩⟩))
lemma L78_m84 (H W:Fam n) (U:Block n) (S:Fam n):
   free H U⊆(S∩pairs (univ:Block n))∪W↔pairs U\(W∪inside H)⊆S:=by
 rw [← L78_m83 U (W∪inside H) S]
 constructor
 · intro h e he
   by_cases hh:e∈inside H
   · exact mem_union.mpr (.inr (mem_union.mpr (.inr hh)))
   rcases mem_union.mp (h (Finset.mem_sdiff.mpr ⟨he,hh⟩)) with h'|h'
   · exact mem_union.mpr (.inl h')
   · exact mem_union.mpr (.inr (mem_union.mpr (.inl h')))
 · intro h e he
   obtain ⟨h₁,h₂⟩:=Finset.mem_sdiff.mp he
   rcases mem_union.mp (h h₁) with h'|h'
   · exact mem_union.mpr (.inl h')
   · exact mem_union.mpr (.inr ((mem_union.mp h').resolve_right h₂))
lemma L78_m85 (b c:ℕ) (hc:2<c) (H W:Fam n) (R:Block n)
   (p:Block n→ℝ) (a:ℝ):
   let D:=pairs (univ:Block n)
   let J:=clean c H R
   let q (e:Block n):=if e∈J then 1-exp (-a) else if e∈D then p e else 0
   let E (U:Block n):=pairs U\(W∪inside H)
   let C (S:Fam n):=∀ U∈tests b H,¬ E U⊆S
   let w (S:Fam n):=exp (-a*num J (fun U=>pairs U⊆S))
   (∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
       likelihood p G*w ((absent G univ∪W)∪inside H)) /
     avoidMass b H W p=
   probBits q (fun S=>C S∧∀ j∈J,¬ insert j (E j)⊆S)/probBits q C:=by
 intro D J q E C w
 let A (S:Fam n):=∀ U∈tests b H,¬ free H U⊆(S∪W)
 let T (j:Block n) (S:Fam n):=pairs j⊆(S∪W)∪inside H
 have ha:(fun S=>A (S∩D))=C:=by
   funext S
   simp only [A,D,L78_m84,C,E]
 have ht:(fun S=>A (S∩D)∧∀ j∈J,¬(j∈S∧T j (S∩D)))=
     (fun S=>C S∧∀ j∈J,¬ insert j (E j)⊆S):=by
   funext S
   simp only [A,T,D,union_assoc,L78_m83,L78_m84,C,E,insert_subset_iff]
 have h₀:probBits q (fun S=>A (S∩D))=avoidMass b H W p:=
   L78_m82 b c hc H W R p a
 have h₁:probBits q (fun S=>A (S∩D)∧∀ j∈J,¬(j∈S∧T j (S∩D)))=
     ∑ G∈allG n with (∀ U∈tests b H,¬ free H U⊆(absent G univ∪W)),
       likelihood p G*w ((absent G univ∪W)∪inside H):=
   L78_m81 b c hc H W R p a
 rw [← h₀,← h₁,ha,ht]
lemma L78_m86 {α:Type} (E:ℕ→Finset α) (m:ℕ):
   avoids (fun i:Fin (m+1)=>E i.val)=
     fun S=>¬E m⊆S∧avoids (fun i:Fin m=>E i.val) S:=by
 funext S
 apply propext
 constructor
 · intro h
   exact ⟨h ⟨m,by omega⟩,fun i=>h ⟨i.val,by omega⟩⟩
 · intro h i
   rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi|hi
   · exact h.2 ⟨i.val,hi⟩
   · change ¬ E i.val⊆S
     rw [hi]
     exact h.1
lemma L78_m87 (C P Q B:ℕ→ℝ) (m:ℕ) (hc:0<C 0)
   (hs:∀ i< m,0<C i→0<C (i+1)∧
     |log (C (i+1)) - log (C i)+P i - Q i|≤B i):
   0<C m∧
   |log (C m/C 0)+(∑ i∈range m,P i) -
     (∑ i∈range m,Q i)|≤∑ i∈range m,B i:=by
 induction m with
 | zero=>simp [div_self hc.ne',hc]
 | succ m ih=>
   obtain ⟨hp,hh⟩:=ih fun i hi=>hs i (by omega)
   obtain ⟨hp',hh'⟩:=hs m (by omega) hp
   refine ⟨hp',?_⟩
   rw [Real.log_div hp.ne' hc.ne',abs_le] at hh
   rw [abs_le] at hh'
   rw [Real.log_div hp'.ne' hc.ne',sum_range_succ,
     sum_range_succ,sum_range_succ,abs_le]
   constructor <;> linarith
lemma L78_m88 (h:BitLoss) (α:Type) [Fintype α] (p:α→ℝ)
   (hp:∀ e,0≤p e∧p e<1) (m:ℕ) (E:Fin m→Finset α)
   (he:∀ i,(E i).Nonempty) (U:Finset α)
   (hc:0<probBits p (avoids E)) (hs:allOn p U≤1/2):
   let C:=probBits p (avoids E)
   let B:=probBits p (fun R=>¬U⊆R∧avoids E R)
   0<B∧|log B - log C|≤2*allOn p U:=by
 intro C B
 let A:=probBits p (fun R=>U⊆R∧avoids E R)
 have ha:0≤A:=L78_m72 p hp _
 have h₁:0≤A/C:=div_nonneg ha hc.le
 have h₂:A/C≤allOn p U:=
   sub_nonneg.mp (h α p hp m E he U ∅ (by simp)).1
 obtain ⟨hb,ht⟩:=L78_m74 hc ha (L78_m73 p (avoids E) U) hs h₂
 refine ⟨hb,?_⟩
 rw [abs_le] at ht ⊢
 constructor <;> nlinarith only [ht,h₁,h₂,hs]
lemma L78_m89 (h:BitLoss) (α:Type) [Fintype α] (p:α→ℝ)
   (hp:∀ e,0≤p e∧p e<1) (l m:ℕ) (E:ℕ→Finset α)
   (he:∀ j<l+m,(E j).Nonempty)
   (hc:0<probBits p (avoids (fun j:Fin l=>E j.val)))
   (hs:∀ i< m,allOn p (E (l+i))≤1/2):
   let C (i:ℕ):=probBits p (avoids (fun j:Fin (l+i)=>E j.val))
   0<C m∧|log (C m/C 0)|≤2*(∑ i∈range m,allOn p (E (l+i))):=by
 intro C
 have step (i:ℕ) (hi:i< m) (hci:0<C i):
     0<C (i+1)∧|log (C (i+1)) - log (C i)+0 - 0|≤
     2*allOn p (E (l+i)):=by
   have hh:=L78_m88 h α p hp (l+i) (fun j:Fin (l+i)=>E j.val)
     (fun j=>he j.val (by omega)) (E (l+i)) hci (hs i hi)
   have heq:C (i+1)=
       probBits p (fun S=>¬ E (l+i)⊆S∧avoids (fun j:Fin (l+i)=>E j.val) S):=by
     unfold C
     rw [← Nat.add_assoc,L78_m86]
   rw [heq,add_zero,sub_zero]
   exact hh
 simpa only [sum_const_zero,add_zero,sub_zero,mul_sum] using
   L78_m87 C (fun _=>0) (fun _=>0) (fun i=>2*allOn p (E (l+i))) m hc step
lemma L78_m90 {C A B v:ℝ} (hc:0<C) (he:A+B=C)
   (hv:A/C=1-exp (-v)):
   B=exp (-v)*C:=by
 rw [div_eq_iff hc.ne'] at hv
 linarith
lemma L78_m91 (h:BitLoss) (α:Type) [Fintype α] (p:α→ℝ)
   (hp:∀ e,0≤p e∧p e<1) (m:ℕ) (E:Fin m→Finset α)
   (he:∀ i,(E i).Nonempty) (U:Finset α)
   (hc:0<probBits p (avoids E)) (hv:∀ i,Disjoint (E i) U)
   (v:ℝ) (hu:allOn p U=1-exp (-v)):
   probBits p (fun R=>¬U⊆R∧avoids E R)=exp (-v)*probBits p (avoids E):=by
 have hh:=h α p hp m E he U ∅ (by simp)
 apply L78_m90 hc (L78_m73 p (avoids E) U)
 have h₁:=hh.1
 have h₂:=hh.2.1
 have hf:(univ.filter fun i=>¬ Disjoint (E i) U)=∅:=by
   ext i
   simp [hv i]
 simp only [hf,sdiff_empty,sum_empty,add_zero,mul_zero] at h₂
 linarith only [h₁,h₂,hu]
lemma L78_m92 (p:Block n→ℝ) (hp:∀ e,0<p e∧p e<1)
   (b:ℕ) (H W:Fam n) (hr:0<ratioAvoid b H W p):
   0<avoidMass b H W p∧
     ∀ U∈tests b H,(pairs U\(W∪inside H)).Nonempty:=by
 have hnone:avoidMass b H W p≠0:=by
   intro he
   simp [ratioAvoid,he] at hr
 have hp':0≤avoidMass b H W p:=by
   apply sum_nonneg
   intro G _
   apply prod_nonneg
   intro e _
   split
   · exact (hp e).1.le
   · exact sub_nonneg.mpr (hp e).2.le
 refine ⟨lt_of_le_of_ne hp' (Ne.symm hnone),?_⟩
 intro U hU
 by_contra h
 have hs:free H U⊆W:=by
   intro e he
   obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp he
   by_contra hw
   apply h
   exact ⟨e,Finset.mem_sdiff.mpr ⟨hm,fun hh=>
     (mem_union.mp hh).elim hw hn⟩⟩
 have he:(allG n).filter (fun G=>
     ∀ V∈tests b H,¬ free H V⊆(absent G univ∪W))=∅:=by
   ext G
   simp only [mem_filter,notMem_empty]
   exact iff_false_intro fun hG=>hG.2 U hU fun _ h'=>
     mem_union.mpr (.inr (hs h'))
 apply hnone
 unfold avoidMass
 rw [he,sum_empty]
lemma L78_m93 (p:Block n→ℝ) (hp:∀ e,0<p e∧p e<1)
   (D J:Fam n) {a:ℝ} (ha:0≤a):
   let q (e:Block n):=if e∈J then 1-exp (-a) else if e∈D then p e else 0
   ∀ e,0≤q e∧q e<1:=by
 intro q e
 unfold q
 split
 · exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)),
     sub_lt_self _ (Real.exp_pos _)⟩
 split
 · exact ⟨(hp e).1.le,(hp e).2⟩
 · exact ⟨le_rfl,one_pos⟩
lemma L78_m94 (x:ℝ):
   0<exp x/(1+exp x)∧exp x/(1+exp x)<1:=by
 constructor
 · positivity
 · rw [div_lt_iff₀ (by positivity)]
   linarith
lemma L78_m95 {X Y Z B δ a A S Q e:ℝ} (hx:0<X) (hy:0<Y) (hz:0<Z)
   (hbase:B=exp (-a*A)*Y/Z)
   (hs:|log (X/Z)+S-Q|≤δ)
   (ht:|log (Y/X)|≤e):
   ∃ d:ℝ,|d|≤δ+e∧B=exp (-a*A-S+Q+d):=by
 refine ⟨log (X/Z)+S-Q+log (Y/X),abs_add_le _ _ |>.trans
   (add_le_add hs ht),?_⟩
 rw [hbase,Real.log_div hx.ne' hz.ne',Real.log_div hy.ne' hx.ne',
   show -a*A-S+Q+(log X-log Z+S-Q+(log Y-log X))=
     -a*A+log Y-log Z by ring,
   Real.exp_sub,Real.exp_add,Real.exp_log hy,Real.exp_log hz]
lemma L78_m96 (h:BitLoss) (α:Type) [Fintype α] (p:α→ℝ)
   (hp:∀ e,0≤p e∧p e<1) (l m:ℕ) (E:ℕ→Finset α)
   (he:∀ j<l+m,(E j).Nonempty)
   (hc:0<probBits p (avoids (fun j:Fin l=>E j.val)))
   (v:ℝ) (hu:∀ i< m,allOn p (E (l+i))=1-exp (-v))
   (hd:∀ i< m,∀ j<l+i,Disjoint (E j) (E (l+i))):
   let C (i:ℕ):=probBits p (avoids (fun j:Fin (l+i)=>E j.val))
   C m=exp (-v*(m:ℝ))*C 0:=by
 intro C
 induction m with
 | zero=>simp
 | succ m ih=>
   have hi:C m=exp (-v*(m:ℝ))*C 0:=
     ih (fun j hj=>he j (by omega)) (fun i hi=>hu i (by omega))
       (fun i hi=>hd i (by omega))
   have hcm:0<C m:=by rw [hi]; exact mul_pos (Real.exp_pos _) hc
   have hs:C (m+1)=exp (-v)*C m:=by
     have hh:=L78_m91 h α p hp (l+m) (fun j:Fin (l+m)=>E j.val)
       (fun j=>he j.val (by omega)) (E (l+m)) hcm
       (fun j=>hd m (by omega) j.val j.isLt) v (hu m (by omega))
     have heq:C (m+1)=probBits p
         (fun S=>¬ E (l+m)⊆S∧avoids (fun j:Fin (l+m)=>E j.val) S):=by
       unfold C
       rw [← Nat.add_assoc,L78_m86]
     rw [heq]
     exact hh
   rw [hs,hi,Nat.cast_succ,← mul_assoc,← Real.exp_add]
   congr 2
   ring
lemma L78_m97 (h:BitLoss) (α:Type) [Fintype α] [dec:DecidableEq α] (p:α→ℝ)
   (hp:∀ e,0≤p e∧p e<1) (l m k b₀:ℕ) (E:ℕ→Finset α)
   (D:∀ i:ℕ,Finset (Fin (l+i)))
   (he:∀ j<l+m+k+b₀,(E j).Nonempty)
   (hd:∀ i< m,∀ j∈D i,¬ Disjoint (E j.val) (E (l+i)))
   (hc:0<probBits p (avoids (fun j:Fin l=>E j.val)))
   (hs:∀ i< m+k,allOn p (E (l+i))≤1/2)
   (a:ℝ) (hu:∀ i<b₀,allOn p (E (l+m+k+i))=1-exp (-a))
   (hf:∀ i<b₀,∀ j<l+m+k+i,Disjoint (E j) (E (l+m+k+i)))
   (B S Q ε:ℝ):
   let C (i:ℕ):=probBits p (avoids (fun j:Fin i=>E j.val))
   let U (i:ℕ):=E (l+i)
   let P (i:ℕ):=allOn p (U i)
   let N (i:ℕ):=(univ:Finset (Fin (l+i))).filter
     fun j=>¬ Disjoint (E j.val) (U i)
   let q (i:ℕ) (j:Fin (l+i)):=allOn p (E j.val\U i)
   let r (i:ℕ):=∑ j∈D i,q i j
   let s (i:ℕ):=∑ j∈N i\D i,q i j
   let loss (i:ℕ):=∑ j∈D i,q i j *
     (∑ j'∈univ with j'≠j∧¬ Disjoint (E j'.val) (U i∪E j.val),
       allOn p (E j'.val\(U i∪E j.val)))
   let cov (i:ℕ):=∑ j∈D i,
     (allOn p (U i∪E j.val) - allOn p (U i)*allOn p (E j.val))
   |a*((b₀:ℝ)-B)|≤ε/100→
   |(∑ i∈range m,P i) - S|≤ε/100→
   |(∑ i∈range m,cov i) - Q|≤ε/100→
   (∑ i∈range m,(2*(P i)^2+10*P i*(s i+(r i)^2+loss i)))≤ε/100→
   2*(∑ i∈range k,allOn p (E (l+m+i)))≤ε/100→
   ∃ δ:ℝ,|δ|≤ε/20∧C (l+m+k+b₀)/C l=exp (-a*B-S+Q+δ):=by
 let chooseEq (γ:Type) [Fintype γ]:DecidableEq γ:=inferInstance
 have hdec:dec=chooseEq α:=Subsingleton.elim _ _
 subst dec
 intro C U P N q r s loss cov hb hP hQ hsum htail
 let X:=C (l+m)
 let Y:=C (l+m+k)
 let Z:=C l
 let μ:=∑ i∈range m,P i
 let ν:=∑ i∈range m,cov i
 have h₁:0<X∧|log (X/Z)+μ-ν|≤ε/100:=by
   suffices ha:0<X∧|log (X/Z)+μ-ν|≤
       ∑ i∈range m,(2*(P i)^2+10*P i*(s i+(r i)^2+loss i)) from
     ⟨ha.1,ha.2.trans hsum⟩
   refine L78_m87 (fun i=>C (l+i)) P cov
     (fun i=>2*(P i)^2+10*P i*(s i+(r i)^2+loss i)) m hc ?_
   intro i hi hci
   let F (j:Fin (l+i)):=E j.val
   have hh:=h α p hp (l+i) F (fun j=>he j.val
     (j.isLt.trans_le (((Nat.add_le_add_left hi.le l).trans (Nat.le_add_right _ _)).trans
       (Nat.le_add_right _ _)))) (U i) (D i) (hd i hi)
   have heq:C (l+(i+1))=probBits p (fun S=>¬ U i⊆S∧avoids F S):=by
     unfold C
     rw [← Nat.add_assoc,L78_m86]
   rw [heq]
   exact L78_m75 hci (L78_m72 p hp _) (L78_m73 p (avoids F) (U i))
     (hs i (hi.trans_le (Nat.le_add_right _ _))) hh.1 hh.2.2
 have h₂:0<Y∧|log (Y/X)|≤ε/100:=by
   have ha:=L78_m89 h α p hp (l+m) k E
     (fun j hj=>he j (Nat.lt_of_lt_of_le hj (le_add_of_nonneg_right (Nat.zero_le b₀)))) h₁.1
     (fun i hi=>by rw [Nat.add_assoc]; exact hs (m+i) (by gcongr))
   exact ⟨ha.1,ha.2.trans htail⟩
 have h₃:C (l+m+k+b₀)/Z=exp (-a*(b₀:ℝ))*Y/Z:=by
   have ha:=L78_m96 h α p hp (l+m+k) b₀ E he h₂.1 a hu hf
   exact congrArg (fun t=>t/Z) ha
 obtain ⟨d₀,hd₀,heq⟩:=L78_m95 h₁.1 h₂.1 hc h₃ h₁.2 h₂.2
 let δ:=d₀ - a*((b₀:ℝ)-B) - (μ-S)+(ν-Q)
 refine ⟨δ,?_,?_⟩
 · change |μ - S|≤ε/100 at hP
   change |ν - Q|≤ε/100 at hQ
   unfold δ
   rw [abs_le] at hb hP hQ hd₀ ⊢
   constructor <;> linarith only [hb,hP,hQ,hd₀]
 change C (l+m+k+b₀)/Z=_
 rw [heq]
 congr 1
 unfold δ
 ring
lemma L78_m98 {c:ℕ}
   (hp:P∈shapes R K c r) (hu:U.card=c) (hc:2<c)
   (hs:pairs U⊆inside P):U∈P:=by
 have hh:=L78_m17 hp
 obtain ⟨⟨hd,_,_,hsize⟩,_⟩:=hh
 obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
 have hpair (z:Fin n) (hz:z∈U) (hne:x≠z):
     ∃ V∈P,x∈V∧z∈V:=by
   have he:({x,z}:Block n)∈pairs U:=
     mem_powersetCard.mpr ⟨insert_subset_iff.mpr
       ⟨hx,singleton_subset_iff.mpr hz⟩,card_pair hne⟩
   obtain ⟨V,hV,hV'⟩:=mem_biUnion.mp (hs he)
   have hv:=(mem_powersetCard.mp hV').1
   exact ⟨V,hV,hv (by simp),hv (by simp)⟩
 have hy:∃ y∈U,x≠y:=by
   by_contra! ha
   have hsub:U⊆{x}:=fun y hy=>mem_singleton.mpr (ha y hy).symm
   have h:=card_le_card hsub
   rw [card_singleton] at h
   omega
 obtain ⟨y,hy,hne⟩:=hy
 obtain ⟨V,hV,hvx,_⟩:=hpair y hy hne
 have hsub:U⊆V:=by
   intro z hz
   by_cases he:x=z
   · exact he ▸ hvx
   obtain ⟨T,hT,htx,htz⟩:=hpair z hz he
   by_cases hv:T=V
   · exact hv ▸ htz
   exact (disjoint_left.mp (hd hT hV hv) htx hvx).elim
 have he:V\U=∅:=by
   rw [← card_eq_zero,card_sdiff_of_subset hsub]
   have hv:=(hsize V hV).2
   omega
 have heq:U=V:=by
   apply Finset.Subset.antisymm hsub
   intro z hz
   by_contra h
   have hm:z∈V\U:=Finset.mem_sdiff.mpr ⟨hz,h⟩
   rw [he] at hm
   exact notMem_empty z hm
 rw [heq]
 exact hV
lemma L78_m99 {c:ℕ}
   (hp:P∈shapes R K c r) (hc:2<c) (H:Fam n):
   let W:=inside P\inside H
   (clean c H R).filter (fun U=>pairs U⊆W∪inside H)=
     P.filter (fun U=>U.card=c∧Disjoint (pairs U) (inside H)):=by
 intro W
 ext U
 simp only [clean,mem_filter,mem_powersetCard]
 constructor
 · rintro ⟨⟨⟨_,hu⟩,hd⟩,hs⟩
   refine ⟨L78_m98 hp hu hc ?_,hu,hd⟩
   intro e he
   exact (Finset.mem_sdiff.mp ((mem_union.mp (hs he)).resolve_right
     (disjoint_left.mp hd he))).1
 · rintro ⟨hU,hu,hd⟩
   have hh:=L78_m17 hp
   refine ⟨⟨⟨?_,hu⟩,hd⟩,?_⟩
   · rw [← hh.1.2.1]
     exact fun _ h=>mem_biUnion.mpr ⟨U,hU,h⟩
   · intro e he
     exact mem_union.mpr (.inl (Finset.mem_sdiff.mpr
       ⟨mem_biUnion.mpr ⟨U,hU,he⟩,disjoint_left.mp hd he⟩))
lemma L78_m100 {c:ℕ}
   (hp:P∈shapes R K c r) (hc:2<c) (H:Fam n):
   let W:=inside P\inside H
   |num (clean c H R) (fun U=>pairs U⊆W∪inside H) - (r c:ℝ)|≤Ipair H P:=by
 intro W
 let ok (U:Block n):=U.card=c∧Disjoint (pairs U) (inside H)
 have hhh:=L78_m17 hp
 have hd:=hhh.1.1
 have hd':(P:Set (Block n)).PairwiseDisjoint (fun U=>pairs U∩inside H):=by
   intro U hU V hV hne
   apply disjoint_left.mpr
   intro e he hf
   obtain ⟨h₁,h₂⟩:=mem_powersetCard.mp (mem_inter.mp he).1
   obtain ⟨v,hv⟩:=card_pos.mp (show 0<e.card by omega)
   exact disjoint_left.mp (hd hU hV hne) (h₁ hv)
     ((mem_powersetCard.mp (mem_inter.mp hf).1).1 hv)
 have hsum:(∑ U∈P,((pairs U∩inside H).card:ℝ))=Ipair H P:=by
   rw [← Nat.cast_sum,← card_biUnion hd']
   unfold Ipair
   have hh:(P.biUnion (fun U=>pairs U∩inside H))=inside H∩inside P:=by
     ext e
     rw [mem_biUnion,mem_inter]
     constructor
     · rintro ⟨U,hU,he⟩
       obtain ⟨h₁,h₂⟩:=mem_inter.mp he
       exact ⟨h₂,mem_biUnion.mpr ⟨U,hU,h₁⟩⟩
     · rintro ⟨h₁,h₂⟩
       obtain ⟨U,hU,he⟩:=mem_biUnion.mp h₂
       exact ⟨U,hU,mem_inter.mpr ⟨he,h₁⟩⟩
   rw [hh]
 have hcnt:(r c:ℝ)=num P (fun U=>U.card=c):=by
   have he:=hhh.2 c (mem_Icc.mpr ⟨by omega,le_rfl⟩)
   rw [← he]
   unfold num
   apply congrArg (fun A:Fam n=>(A.card:ℝ))
   ext U
   simp
 have hfull:num (clean c H R) (fun U=>pairs U⊆W∪inside H)=num P ok:=by
   unfold num
   apply congrArg (fun A:Fam n=>(A.card:ℝ))
   refine Eq.trans ?_ (Eq.trans (L78_m99 hp hc H) ?_)
   · ext U
     simp [W]
   · ext U
     simp [ok]
 rw [hfull,hcnt,abs_sub_comm,L7,L7,← sum_sub_distrib,← hsum]
 refine (abs_sum_le_sum_abs _ _).trans ?_
 apply sum_le_sum
 intro U _
 by_cases hu:U.card=c
 · by_cases h:Disjoint (pairs U) (inside H)
   · simp [ok,hu,h]
   have hpos:0<(pairs U∩inside H).card:=by
     by_contra hh
     apply h
     exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
   simp only [ok,hu,h,if_true,if_false,and_false,sub_zero,abs_of_nonneg
     (by norm_num:(0:ℝ)≤1)]
   exact_mod_cast (show 1≤(pairs U∩inside H).card from hpos)
 · simp [ok,hu]
lemma L78_m101 (hn:cutoff≤n) (h:Dense n b y) (hm:margin y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (had:admB b H P) (l:ℕ)
   (hl:l=1∨l=2):
   let c:=b-1
   let V:=nu M c
   let B:ℝ:=r c
   let q:=if y≤46/100 then B/V else 0
   let a:=(l:ℝ)*q
   let W:=inside P\inside H
   0≤a∧a≤powN n (-8/10)∧
   |a*(num (clean c H R) (fun U=>pairs U⊆W∪inside H) - B)|≤eps n/100:=by
 intro c V B q a W
 have hn₀:=L78_m38 hn
 have hv:powN n (182/100)≤V:=(L78_m49 hn h hm u).1
 have hv':0<V:=lt_of_lt_of_le (Real.rpow_pos_of_pos hn₀ _) hv
 have hq:0≤q∧q≤powN n (-82/100):=by
   unfold q
   split
   · refine ⟨div_nonneg (by unfold B; positivity) hv'.le,?_⟩
     rw [div_le_iff₀ hv']
     apply le_trans (L78_m58 hn h u).1
     apply le_trans _ (mul_le_mul_of_nonneg_left hv (L78_m47 _ _))
     rw [L78_m51 hn,show (-82:ℝ)/100+182/100=1 by norm_num]
     exact (Real.rpow_one _).symm.le
   · exact ⟨le_rfl,(Real.rpow_pos_of_pos hn₀ _).le⟩
 have ha:0≤a:=mul_nonneg (by positivity) hq.1
 have ha':a≤powN n (-8/10):=by
   have hl':(l:ℝ)≤powN n (1/1000):=by
     apply le_trans _ (L78_m52 hn 1 (by norm_num))
     have hu:=(L78_m36 hn).1
     rw [pow_one]
     rcases hl with rfl | rfl <;> push_cast <;> linarith
   apply le_trans (mul_le_mul hl' hq.2 hq.1 (L78_m47 _ _))
   rw [L78_m51 hn]
   exact L78_m50 hn (by norm_num)
 refine ⟨ha,ha',?_⟩
 rw [abs_mul,abs_of_nonneg ha]
 have he:=(L78_m100 hp (L78_m56 hn h) H).trans had.2.1
 apply le_trans (mul_le_mul ha' he (abs_nonneg _) (L78_m47 _ _))
 rw [L78_m51 hn]
 exact le_trans (L78_m50 hn (by norm_num)) (L78_m53 hn)
lemma L78_m102 (g:ℕ→Block n) (l:ℕ) (s:Fam n):
   ∃ f:ℕ→Block n,(∀ i<l,f i=g i)∧
     (∀ x,x∈s↔∃ i,l≤ i∧i<l+s.card∧f i=x)∧
     (∀ i j,l≤ i→i<j→j<l+s.card→f i≠f j):=by
 let u:Fin s.card ≃ ↥s:=(Fintype.equivFinOfCardEq (by simp:Fintype.card ↥s=s.card)).symm
 let f (i:ℕ):=if h:l≤ i∧i-l< s.card then (u ⟨i-l,h.2⟩).val else g i
 refine ⟨f,fun i hi=>dif_neg (fun h=>(not_le_of_gt hi) h.1),?_,?_⟩
 · intro x
   constructor
   · intro hx
     obtain ⟨j,hj⟩:=u.surjective ⟨x,hx⟩
     refine ⟨l+j.val,Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _,?_⟩
     simp [f,j.isLt,hj]
   rintro ⟨i,hi,hi',rfl⟩
   have h:l≤ i∧i-l< s.card:=⟨hi,by omega⟩
   unfold f
   rw [dif_pos h]
   exact (u _).property
 intro i j hi hij hj he
 have h₀:l≤ i∧i-l< s.card:=⟨hi,by omega⟩
 have h₁:l≤j∧j-l< s.card:=⟨by omega,by omega⟩
 unfold f at he
 rw [dif_pos h₀,dif_pos h₁] at he
 have:i-l=j-l:=congrArg Fin.val (u.injective (Subtype.ext he))
 omega
lemma L78_m103 (p:Block n→ℝ) (hp:∀ e,0<p e∧p e<1)
   (D J:Fam n) (a:ℝ) (ha:0≤a) (S:Fam n) (j:Block n) (hj:j∈J):
   let q (e:Block n):=if e∈J then 1-exp (-a) else if e∈D then p e else 0
   allOn q (insert j S)≤a:=by
 intro q
 have hq:∀ e,0≤q e∧q e<1:=L78_m93 p hp D J ha
 have he:q j≤a:=by
   simp only [q,if_pos hj]
   linarith [Real.add_one_le_exp (-a)]
 unfold allOn
 rw [← mul_prod_erase _ q (mem_insert_self j S)]
 exact le_trans (mul_le_of_le_one_right (hq j).1 (prod_le_one
   (fun e _=>(hq e).1) (fun e _=>(hq e).2.le))) he
lemma L78_m104 (b c:ℕ) (hc:2<c) (H W:Fam n)
   (R:Block n) (p:Block n→ℝ) (hp:∀ e,0<p e∧p e<1)
   (hr:0<ratioAvoid b H W p) (a:ℝ) (ha:0≤a) (ha':a≤1/2)
   (l m k b₀:ℕ) (f:ℕ→Block n):
   let F (U:Block n):=pairs U\(W∪inside H)
   let J:=clean c H R
   let C (X:Fam n):=∀ U∈tests b H,¬ F U⊆X
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   let E (i:ℕ):=if i<l then F (f i) else insert (f i) (F (f i))
   (∀ x,x∈tests b H↔∃ i,0≤ i∧i<l∧f i=x)→
   (∀ x,x∈J↔∃ i,l≤ i∧i<l+m+k+b₀∧f i=x)→
   (∀ i<b₀,F (f (l+m+k+i))=∅)→
   (∀ i<b₀,∀ j,l≤j→j<l+m+k+i→f j≠f (l+m+k+i))→
   (∀ X,C X↔avoids (fun j:Fin l=>E j.val) X)∧
   (∀ X,(C X∧∀ j∈J,¬ insert j (F j)⊆X)↔
     avoids (fun j:Fin (l+m+k+b₀)=>E j.val) X)∧
   (∀ j<l+m+k+b₀,(E j).Nonempty)∧
   (∀ i< m+k,allOn q (E (l+i))≤1/2)∧
   (∀ i<b₀,allOn q (E (l+m+k+i))=1-exp (-a))∧
   (∀ i<b₀,∀ j<l+m+k+i,Disjoint (E j) (E (l+m+k+i))):=by
 intro F J C q E hb hm hf hi
 have h₀ (i:ℕ) (h:i<l):E i=F (f i):=if_pos h
 have h₁ (i:ℕ) (h:l≤ i):E i=insert (f i) (F (f i)):=if_neg (by omega)
 have h₂ (i:ℕ) (h:i<b₀):E (l+m+k+i)={f (l+m+k+i)}:=by
   rw [h₁ _ (by omega),hf i h]
   rfl
 have hmem (j:ℕ) (hj:l≤j) (hj':j<l+m+k+b₀):f j∈J:=
   (hm _).mpr ⟨j,hj,hj',rfl⟩
 have hb' (j:ℕ) (hj:j<l):f j∈tests b H:=
   (hb _).mpr ⟨j,Nat.zero_le _,hj,rfl⟩
 have hprefix (X:Fam n):C X↔avoids (fun j:Fin l=>E j.val) X:=by
   constructor
   · intro h i
     change ¬ E i.val⊆X
     rw [h₀ _ i.isLt]
     exact h _ (hb' _ i.isLt)
   · intro h U hU
     obtain ⟨i,_,hi',rfl⟩:=(hb U).mp hU
     rw [← h₀ i hi']
     exact h ⟨i,hi'⟩
 refine ⟨hprefix,?_,?_,?_,?_,?_⟩
 · intro X
   constructor
   · rintro ⟨h,h'⟩ j
     change ¬ E j.val⊆X
     by_cases hj:j.val<l
     · exact (hprefix X).mp h ⟨j.val,hj⟩
     rw [h₁ _ (by omega)]
     exact h' _ (hmem j.val (by omega) j.isLt)
   · intro h
     refine ⟨(hprefix X).mpr (fun j=>h ⟨j.val,by omega⟩),?_⟩
     intro U hU
     obtain ⟨i,hj,hj',rfl⟩:=(hm U).mp hU
     rw [← h₁ i hj]
     exact h ⟨i,hj'⟩
 · intro j _
   by_cases hj:j<l
   · rw [h₀ _ hj]
     exact (L78_m92 p hp b H W hr).2 _ (hb' _ hj)
   rw [h₁ _ (by omega)]
   exact ⟨_,mem_insert_self _ _⟩
 · intro i h
   rw [h₁ _ (by omega)]
   exact (L78_m103 p hp (pairs univ) J a ha (F (f (l+i))) _
     (hmem _ (by omega) (by omega))).trans ha'
 · intro i h
   have hj:=hmem (l+m+k+i) (by omega) (by omega)
   rw [h₂ _ h]
   simp [allOn,q,hj]
 · intro i h j hj
   rw [h₂ _ h]
   have hm':=hmem (l+m+k+i) (by omega) (by omega)
   have hnot:f (l+m+k+i)∉F (f j):=by
     intro hh
     have he:=(mem_powersetCard.mp (Finset.mem_sdiff.mp hh).1).2
     have hc':=(mem_powersetCard.mp (mem_filter.mp hm').1).2
     omega
   have hne:f (l+m+k+i)∉E j:=by
     by_cases hh:j<l
     · rwa [h₀ _ hh]
     rw [h₁ _ (by omega)]
     exact fun he=>(mem_insert.mp he).elim
       (fun he'=>hi i h j (by omega) hj he'.symm) hnot
   apply disjoint_left.mpr
   intro U hU hU'
   rw [mem_singleton.mp hU'] at hU
   exact hne hU
lemma L78_m105 (S J A T K:Fam n) (hu:∀ x,x∈J↔x∈A∨x∈T∨x∈K)
   (ha:Disjoint A K) (ht:Disjoint T K):
   let l:=S.card
   let m:=A.card
   let k:=T.card
   let b₀:=K.card
   ∃ f:ℕ→Block n,
     (∀ x,x∈S↔∃ i,0≤ i∧i<l∧f i=x)∧
     (∀ x,x∈J↔∃ i,l≤ i∧i<l+m+k+b₀∧f i=x)∧
     (∀ x,x∈A↔∃ i,l≤ i∧i<l+m∧f i=x)∧
     (∀ x,x∈T↔∃ i,l+m≤ i∧i<l+m+k∧f i=x)∧
     (∀ x,x∈K↔∃ i,l+m+k≤ i∧i<l+m+k+b₀∧f i=x)∧
     (∀ i<b₀,∀ j,l≤j→j<l+m+k+i→f j≠f (l+m+k+i)):=by
 intro l m k b₀
 obtain ⟨f₀,_,hs,_⟩:=L78_m102 (fun _=>∅) 0 S
 obtain ⟨f₁,h₁,hs₁,_⟩:=L78_m102 f₀ l A
 obtain ⟨f₂,h₂,hs₂,_⟩:=L78_m102 f₁ (l+m) T
 obtain ⟨f,h₃,hs₃,hi⟩:=L78_m102 f₂ (l+m+k) K
 have move {a b:ℕ} {v:ℕ→Block n} (x:Block n) (h:∀ i<b,f i=v i):
     (∃ i,a≤ i∧i<b∧v i=x)↔∃ i,a≤ i∧i<b∧f i=x:=by
   exact ⟨fun ⟨i,hi,hj,he⟩=>⟨i,hi,hj,(h i hj).trans he⟩,
     fun ⟨i,hi,hj,he⟩=>⟨i,hi,hj,(h i hj).symm.trans he⟩⟩
 have hs' (x:Block n):x∈S↔∃ i,0≤ i∧i<l∧f i=x:=by
   rw [hs,Nat.zero_add]
   exact move x fun i h=>(h₃ i (by omega)).trans ((h₂ i (by omega)).trans (h₁ i h))
 have ha' (x:Block n):=(hs₁ x).trans
   (move x fun i h=>(h₃ i (by omega)).trans (h₂ i h))
 have ht' (x:Block n):=(hs₂ x).trans (move x h₃)
 refine ⟨f,hs',?_,ha',ht',hs₃,?_⟩
 · intro x
   rw [hu,ha',ht',hs₃]
   constructor
   · rintro (⟨i,h,h',he⟩|⟨i,h,h',he⟩|⟨i,h,h',he⟩) <;> exact ⟨i,by omega,by omega,he⟩
   · rintro ⟨i,h,h',he⟩
     by_cases h₀:i<l+m
     · exact .inl ⟨i,h,h₀,he⟩
     by_cases h₄:i<l+m+k
     · exact .inr (.inl ⟨i,by omega,h₄,he⟩)
     exact .inr (.inr ⟨i,by omega,h',he⟩)
 · intro i hi' j hj hj' he
   have hk:f j∈K:=(hs₃ _).mpr ⟨l+m+k+i,by omega,by omega,he.symm⟩
   by_cases h₀:j<l+m
   · exact disjoint_left.mp ha ((ha' _).mpr ⟨j,hj,h₀,rfl⟩) hk
   by_cases h₄:j<l+m+k
   · exact disjoint_left.mp ht ((ht' _).mpr ⟨j,by omega,h₄,rfl⟩) hk
   exact hi j (l+m+k+i) (by omega) hj' (by omega) he
lemma L78_m106 {c:ℕ} (H W:Fam n) (R:Block n) (b:ℕ):
   let J:=clean c H R
   let S:=tests b H
   let A:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧1<(pairs U∩W).card)
   let K:=J.filter (fun U=>pairs U⊆W∪inside H)
   let l:=S.card
   let m:=A.card
   let k:=T.card
   let b₀:=K.card
   (b₀:ℝ)=num J (fun U=>pairs U⊆W∪inside H)∧
   ∃ f:ℕ→Block n,
     (∀ x,x∈S↔∃ i,0≤ i∧i<l∧f i=x)∧
     (∀ x,x∈J↔∃ i,l≤ i∧i<l+m+k+b₀∧f i=x)∧
     (∀ x,x∈A↔∃ i,l≤ i∧i<l+m∧f i=x)∧
     (∀ x,x∈T↔∃ i,l+m≤ i∧i<l+m+k∧f i=x)∧
     (∀ i<b₀,pairs (f (l+m+k+i))\(W∪inside H)=∅)∧
     (∀ i<b₀,∀ j,l≤j→j<l+m+k+i→f j≠f (l+m+k+i)):=by
 intro J S A T K l m k b₀
 have hu (x:Block n):x∈J↔x∈A∨x∈T∨x∈K:=by
   simp only [A,T,K,mem_filter]
   by_cases h:pairs x⊆W∪inside H
   · simp [h]
   by_cases hh:(pairs x∩W).card≤1
   · simp [h,hh]
   · simp [h,hh,lt_of_not_ge hh]
 have ha:Disjoint A K:=by
   apply disjoint_left.mpr
   intro x hx hk
   simp only [A,K,mem_filter] at hx hk
   exact hx.2.1 hk.2
 have ht:Disjoint T K:=by
   apply disjoint_left.mpr
   intro x hx hk
   simp only [T,K,mem_filter] at hx hk
   exact hx.2.1 hk.2
 obtain ⟨f,h₀,h₁,h₂,h₃,h₄,h₅⟩:=L78_m105 S J A T K hu ha ht
 refine ⟨?_,f,h₀,h₁,h₂,h₃,?_,h₅⟩
 · unfold b₀ K num
   apply congrArg (fun Z:Fam n=>(Z.card:ℝ))
   ext e
   simp
 · intro i hi
   have hk:f (l+m+k+i)∈K:=(h₄ _).mpr ⟨l+m+k+i,by omega,by omega,rfl⟩
   simp only [K,mem_filter] at hk
   have he:=hk.2
   apply eq_empty_iff_forall_notMem.mpr
   intro e hm
   exact (Finset.mem_sdiff.mp hm).2 (he (Finset.mem_sdiff.mp hm).1)
lemma L78_m107 (hn:cutoff≤n):
   let δ:=powN n (-4/10)
   0≤δ∧δ≤1∧δ^2=powN n (-8/10)∧δ^2≤1/2∧
     δ^3=powN n (-12/10)∧15*(2*(n:ℝ))*δ^3≤eps n/100:=by
 intro δ
 have h₀:0≤δ:=by unfold δ powN; positivity
 have h₁:δ≤1:=by
   apply le_trans (L78_m50 hn (by norm_num:(-4:ℝ)/10≤0))
   rw [powN,Real.rpow_zero]
 have h₂:δ^2=powN n (-8/10):=by
   unfold δ
   rw [pow_two,L78_m51 hn,show (-4:ℝ)/10+-4/10=-8/10 by norm_num]
 have h₃:δ^3=powN n (-12/10):=by
   rw [show (3:ℕ)=2+1 by norm_num,pow_succ,h₂]
   unfold δ
   rw [L78_m51 hn,show (-8:ℝ)/10+-4/10=-12/10 by norm_num]
 have h₄:30≤powN n (1/1000):=L78_m65 hn (by norm_num)
 refine ⟨h₀,h₁,h₂,?_,h₃,?_⟩
 · rw [h₂]
   have h:=L78_m53 hn
   have he:err n≤1/100:=min_le_left _ _
   unfold eps at h
   apply le_trans (L78_m50 hn (by norm_num:(-8:ℝ)/10≤-1/100))
   linarith
 · rw [h₃,show 15*(2*(n:ℝ))=30*powN n 1 by rw [powN,Real.rpow_one]; ring,
     mul_assoc,L78_m51 hn]
   apply le_trans (mul_le_mul_of_nonneg_right h₄ (L78_m47 _ _))
   rw [L78_m51 hn]
   exact (L78_m50 hn (by norm_num)).trans (L78_m53 hn)
lemma L78_m108 (hn:cutoff≤n) (h:Dense n b y):
   let t:=powN n (-8/10)
   let η:=powN n (-7/10)
   let d₀:=b.choose 2+1
   0≤η∧η≤1∧0≤t∧t≤1/2∧
   2*((3*d₀:ℕ):ℝ)*(2*t)≤η:=by
 intro t η d₀
 have hnp:=L78_m38 hn
 have hη:η≤1:=by
   apply le_trans (L78_m50 hn (by norm_num:(-7:ℝ)/10≤0))
   rw [powN,Real.rpow_zero]
 have ht:0≤t:=by unfold t powN; positivity
 refine ⟨by unfold η powN; positivity,hη,ht,?_,?_⟩
 · exact (L78_m107 hn).2.2.1.symm.le.trans (L78_m107 hn).2.2.2.1
 have hd:12*(d₀:ℝ)≤powN n (1/1000):=by
   have hl:=(L78_m36 hn).1
   have hb:=(L78_m42 hn h).2.1
   have hh:=(L78_m54 b).2.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
   apply le_trans _ (L78_m52 hn 3 (by norm_num))
   unfold d₀
   rw [Nat.cast_add,Nat.cast_one]
   unfold d at hh
   have hv:=mul_le_mul_of_nonneg_right (show 60≤L n by linarith) (sq_nonneg (L n))
   nlinarith only [hh,hv,hl]
 rw [Nat.cast_mul,Nat.cast_ofNat]
 apply le_trans (show 2*(3*(d₀:ℝ))*(2*t)≤powN n (1/1000)*t by
   linarith only [mul_le_mul_of_nonneg_right hd ht])
 unfold t η
 rw [L78_m51 hn]
 exact L78_m50 hn (by norm_num)
lemma L78_m109 {R T:Block n} {c:ℕ} (hs:T⊆R) (ht:T.card≤c):
   ((R.powersetCard c).filter (fun U=>T⊆U)).card=
     (R.card-T.card).choose (c-T.card):=by
 have hc:((R\T).powersetCard (c-T.card)).card=
     (R.card-T.card).choose (c-T.card):=by
   rw [card_powersetCard,card_sdiff_of_subset hs]
 rw [← hc]
 refine card_bij' (fun U _=>U\T) (fun V _=>V∪T) ?_ ?_ ?_ ?_
 · intro U hU
   obtain ⟨h,hsub⟩:=mem_filter.mp hU
   obtain ⟨hu,hu'⟩:=mem_powersetCard.mp h
   apply mem_powersetCard.mpr
   refine ⟨?_,?_⟩
   · intro i hi
     obtain ⟨h₁,h₂⟩:=Finset.mem_sdiff.mp hi
     exact Finset.mem_sdiff.mpr ⟨hu h₁,h₂⟩
   rw [card_sdiff_of_subset hsub,hu']
 · intro V hV
   obtain ⟨hv,hv'⟩:=mem_powersetCard.mp hV
   have hd:Disjoint V T:=
     disjoint_left.mpr fun _ h=>(Finset.mem_sdiff.mp (hv h)).2
   apply mem_filter.mpr
   refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,subset_union_right⟩
   · exact union_subset (fun _ h=>(Finset.mem_sdiff.mp (hv h)).1) hs
   rw [card_union_of_disjoint hd,hv',Nat.sub_add_cancel ht]
 · intro U hU
   exact sdiff_union_of_subset (mem_filter.mp hU).2
 · intro V hV
   have hs':=(mem_powersetCard.mp hV).1
   ext i
   simp only [Finset.mem_sdiff,mem_union]
   exact ⟨fun h=>h.1.resolve_right h.2,fun h=>⟨Or.inl h,(Finset.mem_sdiff.mp (hs' h)).2⟩⟩
lemma L78_m110 {R T:Block n} {c:ℕ} (hs:T⊆R) (ht:T.card≤c):
   (∑ U∈R.powersetCard c,if T⊆U then (1:ℝ) else 0)=
     ((R.card-T.card).choose (c-T.card):ℝ):=by
 rw [sum_boole,L78_m109 hs ht]
lemma L78_m111 (R:Block n) {c s:ℕ} (hs:s≤c):
   (R.card.choose s:ℝ)*((R.card-s).choose (c-s):ℝ)=
     (R.card.choose c:ℝ)*(c.choose s:ℝ):=by
 norm_cast
 symm
 exact Nat.choose_mul hs
lemma L78_m112 {i s:ℕ}:
   (i.choose (s+1):ℝ)*((s:ℝ)+1)=(i.choose s:ℝ)*((i-s:ℕ):ℝ):=by
 exact_mod_cast Nat.choose_succ_right_eq i s
lemma L78_m113 (hn:cutoff≤n) (h:Dense n b y):
   (b:ℝ)≤powN n (1/1000)∧
   2*(b:ℝ)^3≤powN n (1/1000)∧
   (b:ℝ)+1≤powN n (1/1000)∧
   (b:ℝ)≤(n:ℝ)/4∧(1024:ℝ)≤powN n (1/1000):=by
 have hl:=(L78_m36 hn).1
 have hb:=(L78_m42 hn h).2.1
 have ht:=L78_m52 hn 4 (by norm_num)
 have he:L n^2≤(n:ℝ):=by
   apply le_trans (L78_m52 hn 2 (by norm_num))
   apply le_trans (L78_m50 hn (by norm_num:(1:ℝ)/1000≤1))
   exact (Real.rpow_one _).le
 have h₁:=L78_m52 hn 2 (by norm_num)
 have h₂:=pow_le_pow_left₀ (Nat.cast_nonneg b) hb 3
 have h₃:=mul_le_mul_of_nonneg_right (show 16≤L n by linarith)
   (show 0≤L n^3 from pow_nonneg (by linarith) _)
 exact ⟨by nlinarith only [hl,hb,h₁],by linarith only [ht,h₂,h₃],
   by nlinarith only [hl,hb,h₁],by nlinarith only [hl,hb,he],by nlinarith only [hl,h₁]⟩
lemma L78_m114 (n:ℕ):(n:ℝ)=powN n 1:=(Real.rpow_one _).symm
lemma L78_m115 (hn:cutoff≤n) (h:Dense n b y)
   {m i:ℕ} (hm:85*n≤100*m) (hi:i+1≤b):
   (m.choose i:ℝ)*((b:ℝ)*b)≤(m.choose (i+1):ℝ)*powN n (-999/1000):=by
 obtain ⟨_,h₂,_,hb,_⟩:=L78_m113 hn h
 have hm':(85:ℝ)*n≤100*(m:ℝ):=by exact_mod_cast hm
 have hi':(i:ℝ)+1≤b:=by exact_mod_cast hi
 have hp:=L78_m38 hn
 have hM:i≤ m:=by exact_mod_cast (show (i:ℝ)≤ m by linarith)
 have hl:(n:ℝ)/2≤((m-i:ℕ):ℝ):=by rw [Nat.cast_sub hM]; linarith
 have hx:((b:ℝ)*b)*((i:ℝ)+1)≤((m-i:ℕ):ℝ)*powN n (-999/1000):=by
   apply le_trans (mul_le_mul_of_nonneg_left hi' (by positivity))
   apply le_trans _ (mul_le_mul_of_nonneg_right hl (L78_m47 _ _))
   have h':powN n (1/1000)≤(n:ℝ)*powN n (-999/1000):=by
     rw [L78_m114 n,L78_m51 hn]
     exact L78_m50 hn (by norm_num)
   linarith only [h₂,h']
 apply le_of_mul_le_mul_right _ (show 0<(i:ℝ)+1 by positivity)
 rw [mul_right_comm (m.choose (i+1):ℝ),L78_m112,mul_assoc (m.choose i:ℝ),
   mul_assoc (m.choose i:ℝ) ((m-i:ℕ):ℝ)]
 exact mul_le_mul_of_nonneg_left hx (by positivity)
lemma L78_m116 (hn:cutoff≤n) (h:Dense n b y)
   {m j s:ℕ} (hm:85*n≤100*m) (hj:j≤b) (hs:s≤j):
   (m.choose (j-s):ℝ)*((b:ℝ)*b)^s≤(m.choose j:ℝ)*powN n (-999/1000)^s:=by
 induction s with
 | zero=>simp
 | succ s ih=>
   have he:j-(s+1)+1=j-s:=by omega
   have hh:=L78_m115 hn h hm (show j-(s+1)+1≤b by omega)
   rw [he] at hh
   rw [pow_succ,pow_succ,← mul_assoc,mul_right_comm,← mul_assoc (m.choose j:ℝ)]
   apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
   rw [mul_right_comm]
   exact mul_le_mul_of_nonneg_right (ih (by omega)) (L78_m47 _ _)
lemma L78_m117 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) {R T:Block n} (hr:R.card=M)
   (hs:T.card≤4):
   (∑ U∈R.powersetCard (b-1),if T⊆U then (1:ℝ) else 0)≤
     M.choose (b-1)*powN n (4/1000-(T.card:ℝ)):=by
 by_cases ht:T⊆R∧T.card≤b-1
 · rw [L78_m110 ht.1 ht.2,hr]
   have hb:(1:ℝ)≤b:=by exact_mod_cast (L78_m42 hn h).1
   have hu:=L78_m116 hn h u.params.1 (Nat.sub_le b 1) ht.2
   refine le_trans ?_ (hu.trans ?_)
   · apply le_trans (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le M T.card)))
     exact le_mul_of_one_le_right (by positivity)
       (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb hb))
   · apply mul_le_mul_of_nonneg_left _ (by positivity)
     have hs':(T.card:ℝ)≤4:=by exact_mod_cast hs
     unfold powN
     rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
     exact L78_m50 hn (by linarith only [hs'])
 · have he:(R.powersetCard (b-1)).filter (fun U=>T⊆U)=∅:=by
     apply eq_empty_iff_forall_notMem.mpr
     intro U hu
     obtain ⟨h₁,h₂⟩:=mem_filter.mp hu
     obtain ⟨h₃,h₄⟩:=mem_powersetCard.mp h₁
     exact ht ⟨fun _ h'=>h₃ (h₂ h'),(card_le_card h₂).trans h₄.le⟩
   rw [sum_boole,he]
   simp
   unfold powN
   positivity
lemma L78_m118 (R:Block n) (W:Fam n) {c:ℕ}
   (hs:W⊆pairs R) (hc:2≤c) (hr:2≤R.card):
   (∑ U∈R.powersetCard c,((pairs U∩W).card:ℝ))=
     (R.card.choose c:ℝ)*(W.card*d c/d R.card):=by
 have hi (U:Block n):
     ((pairs U∩W).card:ℝ)=∑ e∈W,if e⊆U then (1:ℝ) else 0:=by
   rw [sum_boole]
   have he:pairs U∩W=W.filter (fun e=>e⊆U):=by
     ext e
     simp only [mem_inter,mem_filter,pairs,mem_powersetCard]
     exact ⟨fun h=>⟨h.2,h.1.1⟩,fun h=>
       ⟨⟨h.2,(mem_powersetCard.mp (hs h.1)).2⟩,h.1⟩⟩
   rw [he]
 have hd:0<d R.card:=by unfold d; exact_mod_cast Nat.choose_pos hr
 simp only [hi]
 rw [sum_comm]
 calc
   _=∑ _e∈W,(((R.card-2).choose (c-2)):ℝ):=by
     apply sum_congr rfl
     intro e he
     obtain ⟨hu,h₂⟩:=mem_powersetCard.mp (hs he)
     rw [L78_m110 hu (h₂.le.trans hc),h₂]
   _=_:=by
     rw [sum_const,nsmul_eq_mul,← mul_div_assoc,eq_div_iff hd.ne']
     have he:=L78_m111 R hc
     unfold d
     rw [mul_left_comm (R.card.choose c:ℝ),← he]
     ring
lemma L78_m119 {c:ℕ} (hp:P∈shapes R K c r)
   (H:Fam n) (v:Fin n):
   ((inside P\inside H).filter fun e=>v∈e).card≤c.choose 2:=by
 have hh:=L78_m17 hp
 obtain ⟨⟨hd,_,_,hs⟩,_⟩:=hh
 let A:=(inside P\inside H).filter fun e=>v∈e
 by_cases ht:A.Nonempty
 · obtain ⟨e,he⟩:=ht
   obtain ⟨hm,hv⟩:=mem_filter.mp he
   obtain ⟨U,hu,he'⟩:=mem_biUnion.mp (Finset.mem_sdiff.mp hm).1
   have hv':=(mem_powersetCard.mp he').1 hv
   have ha:A⊆pairs U:=by
     intro f hf
     obtain ⟨hm',hvf⟩:=mem_filter.mp hf
     obtain ⟨V,hV,hf'⟩:=mem_biUnion.mp (Finset.mem_sdiff.mp hm').1
     by_cases h:V=U
     · exact h ▸ hf'
     exact (disjoint_left.mp (hd hV hu h)
       ((mem_powersetCard.mp hf').1 hvf) hv').elim
   apply (card_le_card ha).trans
   rw [pairs,card_powersetCard]
   exact Nat.choose_le_choose 2 (hs _ hu).2
 · change A.card≤_
   rw [not_nonempty_iff_eq_empty.mp ht]
   simp
lemma L78_m120 {c:ℕ} (hp:P∈shapes R K c r)
   (H:Fam n) {f:Block n} (hf:f.card=2):
   (((inside P\inside H).filter (fun e=>¬Disjoint e f)).card:ℝ)≤2*d c:=by
 obtain ⟨x,y,_,rfl⟩:=card_eq_two.mp hf
 let W:=inside P\inside H
 have hs:W.filter (fun e=>¬ Disjoint e ({x,y}:Block n))⊆
     (W.filter fun e=>x∈e)∪(W.filter fun e=>y∈e):=by
   intro e he
   obtain ⟨h,hd⟩:=mem_filter.mp he
   by_cases hx:x∈e
   · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,hx⟩))
   apply mem_union.mpr
   right
   apply mem_filter.mpr
   refine ⟨h,?_⟩
   by_contra hy
   apply hd
   apply disjoint_left.mpr
   intro v hv h'
   simp at h'
   rcases h' with rfl | rfl
   · exact hx hv
   exact hy hv
 have ha:=(card_le_card hs).trans ((card_union_le _ _).trans
   (Nat.add_le_add (L78_m119 hp H x) (L78_m119 hp H y)))
 unfold d
 rw [two_mul]
 exact_mod_cast ha
lemma L78_m121 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) {R e f:Block n} (hr:R.card=M)
   (he:e.card=2) (hf:f.card=2):
   (∑ U∈R.powersetCard (b-1),if e≠f∧e∪f⊆U then (1:ℝ) else 0)≤
     (M.choose (b-1):ℝ)*powN n (-3996/1000) +
     (if ¬Disjoint e f then (1:ℝ) else 0) *
       ((M.choose (b-1):ℝ)*powN n (-2996/1000)):=by
 have hs:(e∪f).card≤4:=(card_union_le e f).trans (by omega)
 by_cases hne:e=f
 · simp [hne]
   unfold powN
   split_ifs <;> positivity
 have hlo:3≤(e∪f).card:=by
   by_contra hc
   have h₁:e∪f=e:=eq_of_subset_of_card_le subset_union_left
     (by omega) |>.symm
   have h₂:e∪f=f:=eq_of_subset_of_card_le subset_union_right
     (by omega) |>.symm
   exact hne (h₁.symm.trans h₂)
 simp only [Ne,hne,not_false_eq_true,true_and]
 apply (L78_m117 hn h u hr hs).trans
 by_cases hd:Disjoint e f
 · rw [if_neg (not_not.mpr hd),zero_mul,add_zero,card_union_of_disjoint hd,he,hf]
   exact mul_le_mul_of_nonneg_left (L78_m50 hn (by norm_num)) (by positivity)
 rw [if_pos hd,one_mul]
 have hh:(3:ℝ)≤(e∪f).card:=by exact_mod_cast hlo
 have hs':0≤(M.choose (b-1):ℝ)*powN n (-3996/1000):=by unfold powN; positivity
 have h₁:=L78_m50 hn (show 4/1000-((e∪f).card:ℝ)≤-2996/1000 by linarith)
 exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left hs')
lemma L78_m122 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) {R f:Block n}
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M) (hf:f.card=2):
   let W:=inside P\inside H
   (∑ U∈R.powersetCard (b-1),∑ e∈W,
     if e≠f∧e∪f⊆U then (1:ℝ) else 0)≤
       (M.choose (b-1):ℝ)*powN n (-298/100):=by
 intro W
 let D:ℝ:=M.choose (b-1)
 have hD:0≤D:=by unfold D; positivity
 obtain ⟨hw,hd⟩:=L78_m68 hn h u hp
 have hi:=(L78_m120 hp H hf).trans hd
 rw [sum_comm]
 calc
   _≤∑ e∈W,(D*powN n (-3996/1000) +
       (if ¬Disjoint e f then (1:ℝ) else 0)*(D*powN n (-2996/1000))):=by
     apply sum_le_sum
     intro e he
     have hm:=(L78_m19 hp H).2 he
     exact L78_m121 hn h u hr (mem_powersetCard.mp
       (Finset.mem_sdiff.mp hm).1).2 hf
   _≤powN n (1001/1000)*(D*powN n (-3996/1000)) +
       powN n (1/1000)*(D*powN n (-2996/1000)):=by
     rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,
       sum_boole]
     exact add_le_add (mul_le_mul_of_nonneg_right hw (by unfold powN; positivity))
       (mul_le_mul_of_nonneg_right hi (by unfold powN; positivity))
   _=D*(2*powN n (-2995/1000)):=by
     rw [mul_left_comm (powN n (1001/1000)),mul_left_comm (powN n (1/1000)),
       L78_m51 hn,L78_m51 hn]
     norm_num
     ring
   _≤_:=by
     apply mul_le_mul_of_nonneg_left _ hD
     have htwo:2≤powN n (1/1000):=L78_m65 hn (by norm_num)
     apply le_trans (mul_le_mul_of_nonneg_right htwo (by unfold powN; positivity))
     rw [L78_m51 hn]
     exact L78_m50 hn (by norm_num)
lemma L78_m123 (hn:cutoff≤n) {x y z:ℝ}
   (hx:x+1/1000≤z) (hy:y+1/1000≤z):
   powN n x+powN n y≤powN n z:=by
 have hd:2≤powN n (1/1000):=L78_m65 hn (by norm_num)
 apply le_trans (add_le_add (L78_m50 hn (show x≤z-1/1000 by linarith))
   (L78_m50 hn (show y≤z-1/1000 by linarith)))
 rw [← two_mul]
 apply le_trans (mul_le_mul_of_nonneg_right hd (L78_m47 _ _))
 rw [L78_m51 hn]
 exact L78_m50 hn (by linarith)
lemma L78_m124 (hn:cutoff≤n) {x y z:ℝ} {A B:ℝ}
   (ha:A≤powN n x) (hb:B≤powN n y)
   (hx:x+1/1000≤z) (hy:y+1/1000≤z):
   A+B≤powN n z:=(add_le_add ha hb).trans (L78_m123 hn hx hy)
lemma L78_m125 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M):
   let W:=inside P\inside H
   let G:=inside H∪W
   (∑ U∈R.powersetCard (b-1),∑ f∈G,∑ e∈W,
     if e≠f∧e∪f⊆U then (1:ℝ) else 0)≤
       (M.choose (b-1):ℝ)*powN n (-14/10):=by
 intro W G
 let D:ℝ:=M.choose (b-1)
 have hD:0≤D:=by unfold D; positivity
 have hg:(G.card:ℝ)≤powN n (153/100):=by
   have h₁:=L78_m60 hn h u
   have h₂:=(L78_m68 hn h u hp).1.trans
     (L78_m50 hn (by norm_num:(1001:ℝ)/1000≤152/100))
   have hh:(G.card:ℝ)≤(inside H).card+(W.card:ℝ):=by
     exact_mod_cast card_union_le (inside H) W
   exact hh.trans (L78_m124 hn h₁ h₂ (by norm_num) (by norm_num))
 rw [sum_comm]
 calc
   _≤∑ _f∈G,D*powN n (-298/100):=by
     apply sum_le_sum
     intro f hf
     apply L78_m122 hn h u hp hr
     rcases mem_union.mp hf with h₁|h₂
     · obtain ⟨_,_,he⟩:=mem_biUnion.mp h₁
       exact (mem_powersetCard.mp he).2
     · obtain ⟨_,_,he⟩:=mem_biUnion.mp (Finset.mem_sdiff.mp h₂).1
       exact (mem_powersetCard.mp he).2
   _≤_:=by
     rw [sum_const,nsmul_eq_mul,mul_left_comm]
     apply mul_le_mul_of_nonneg_left _ hD
     apply le_trans (mul_le_mul_of_nonneg_right hg (L78_m47 _ _))
     rw [L78_m51 hn]
     exact L78_m50 hn (by norm_num)
lemma L78_m126 {c:ℕ}:
   (R.card.choose c:ℝ) - ((clean c H R).card:ℝ)≤
     ∑ f∈inside H,∑ U∈R.powersetCard c,if f⊆U then (1:ℝ) else 0:=by
 let J:=clean c H R
 let X:=R.powersetCard c
 have hs:J⊆X:=filter_subset _ _
 have he:((X\J).card:ℝ)=(R.card.choose c:ℝ) - (J.card:ℝ):=by
   rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
   unfold X
   rw [card_powersetCard]
 rw [← he,sum_comm]
 calc
   _=∑ _U∈X\J,(1:ℝ):=by simp
   _≤∑ U∈X\J,∑ f∈inside H,if f⊆U then (1:ℝ) else 0:=by
     apply sum_le_sum
     intro U hu
     obtain ⟨hm,hj⟩:=Finset.mem_sdiff.mp hu
     have hd:¬ Disjoint (pairs U) (inside H):=by
       intro hh
       apply hj
       simp only [J,clean,mem_filter]
       exact ⟨hm,hh⟩
     obtain ⟨f,hf,hf'⟩:=not_disjoint_iff.mp hd
     apply le_trans _ (single_le_sum (f:=fun i=>if i⊆U then (1:ℝ) else 0) (fun i _=>by split_ifs <;> norm_num) hf')
     rw [if_pos (mem_powersetCard.mp hf).1]
   _≤_:=sum_le_sum_of_subset_of_nonneg
     (fun _ h=>(Finset.mem_sdiff.mp h).1)
     (fun _ _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num)
lemma L78_m127 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) (hr:R.card=M):
   (M.choose (b-1):ℝ) - ((clean (b-1) H R).card:ℝ)≤
     (M.choose (b-1):ℝ)*powN n (-45/100):=by
 have he:=L78_m126 (R:=R) (H:=H) (c:=b-1)
 rw [hr] at he
 apply he.trans
 calc
   _≤∑ _f∈inside H,(M.choose (b-1):ℝ)*powN n (-1996/1000):=by
     apply sum_le_sum
     intro f hf
     obtain ⟨_,_,hm⟩:=mem_biUnion.mp hf
     have h₂:=(mem_powersetCard.mp hm).2
     apply (L78_m117 hn h u hr (show f.card≤4 by omega)).trans
     rw [h₂]
     exact mul_le_mul_of_nonneg_left (L78_m50 hn (by norm_num)) (by positivity)
   _≤_:=by
     rw [sum_const,nsmul_eq_mul,mul_left_comm]
     apply mul_le_mul_of_nonneg_left _ (by positivity)
     apply le_trans (mul_le_mul_of_nonneg_right (L78_m60 hn h u) (L78_m47 _ _))
     rw [L78_m51 hn]
     exact L78_m50 hn (by norm_num)
lemma L78_m128 {c:ℕ}
   (hc:2<c) (hU:U∈R.powersetCard c):
   let W:=inside P\inside H
   let T:=(clean c H R).filter (fun V=>¬ pairs V⊆W∪inside H∧(pairs V∩W).card≤1)
   U∈T↔Disjoint (pairs U) (inside H)∧(pairs U∩W).card≤1:=by
 intro W T
 simp only [T,clean,mem_filter]
 refine ⟨fun h=>⟨h.1.2,h.2.2⟩,fun h=>⟨⟨hU,h.1⟩,?_,h.2⟩⟩
 intro hs
 have he:pairs U⊆pairs U∩W:=by
   intro e he
   exact mem_inter.mpr ⟨he,(mem_union.mp (hs he)).resolve_right
     (disjoint_left.mp h.1 he)⟩
 have h':=(card_le_card he).trans h.2
 rw [pairs,card_powersetCard,(mem_powersetCard.mp hU).2] at h'
 have hl:(3:ℕ).choose 2≤1:=(Nat.choose_le_choose 2 hc).trans h'
 norm_num [Nat.choose] at hl
lemma L78_m129 {c:ℕ}
   (hc:2<c) (hU:U∈R.powersetCard c):
   let W:=inside P\inside H
   let T:=(clean c H R).filter (fun V=>¬ pairs V⊆W∪inside H∧(pairs V∩W).card≤1)
   U∉T→((pairs U∩W).card:ℝ)≤
     ∑ f∈inside H∪W,∑ e∈W,if e≠f∧e∪f⊆U then (1:ℝ) else 0:=by
 intro W T ht
 rw [sum_comm]
 calc
   _=∑ _e∈pairs U∩W,(1:ℝ):=by simp
   _≤∑ e∈pairs U∩W,∑ f∈inside H∪W,
       if e≠f∧e∪f⊆U then (1:ℝ) else 0:=by
     apply sum_le_sum
     intro e he
     obtain ⟨he₁,he₂⟩:=mem_inter.mp he
     have hh:∃ f∈inside H∪W,e≠f∧e∪f⊆U:=by
       by_cases hd:Disjoint (pairs U) (inside H)
       · by_contra hno
         apply ht
         apply (L78_m128 (P:=P) (H:=H) hc hU).mpr
         refine ⟨hd,?_⟩
         have hs:pairs U∩W⊆{e}:=by
           intro f hf
           obtain ⟨hf₁,hf₂⟩:=mem_inter.mp hf
           rw [mem_singleton]
           by_contra hne
           exact hno ⟨f,mem_union.mpr (.inr hf₂),Ne.symm hne,
             union_subset (mem_powersetCard.mp he₁).1
               (mem_powersetCard.mp hf₁).1⟩
         exact (card_le_card hs).trans (by simp)
       obtain ⟨f,hf,hf'⟩:=not_disjoint_iff.mp hd
       exact ⟨f,mem_union.mpr (.inl hf'),fun h=>(Finset.mem_sdiff.mp he₂).2
         (h.symm ▸ hf'),union_subset (mem_powersetCard.mp he₁).1
           (mem_powersetCard.mp hf).1⟩
     obtain ⟨f,hf,hf'⟩:=hh
     apply le_trans _ (single_le_sum (f:=fun i=>if e≠i∧e∪i⊆U then (1:ℝ) else 0) (fun i _=>by split_ifs <;> norm_num) hf)
     rw [if_pos hf']
   _≤_:=sum_le_sum_of_subset_of_nonneg
     (fun _ h=>(mem_inter.mp h).2)
     (fun _ _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num)
lemma L78_m130 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M):
   let W:=inside P\inside H
   let J:=clean (b-1) H R
   let T:=J.filter (fun V=>¬ pairs V⊆W∪inside H∧(pairs V∩W).card≤1)
   let X:=R.powersetCard (b-1)
   let m (U:Block n):=((pairs U∩W).card:ℝ)
   (J.card:ℝ) - (T.card:ℝ)≤(∑ U∈X\T,m U)∧
   (∑ U∈X\T,m U)≤(M.choose (b-1):ℝ)*powN n (-14/10):=by
 intro W J T X m
 have hs:T⊆J:=filter_subset _ _
 have hs':J⊆X:=filter_subset _ _
 constructor
 · have hc:((J\T).card:ℝ)=(J.card:ℝ) - (T.card:ℝ):=by
     rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
   rw [← hc]
   calc
     _=∑ _U∈J\T,(1:ℝ):=by simp
     _≤∑ U∈J\T,m U:=by
       apply sum_le_sum
       intro U hu
       obtain ⟨hj,ht⟩:=Finset.mem_sdiff.mp hu
       have h₁:=hs' hj
       simp only [J,clean,mem_filter] at hj
       have hm:¬ (pairs U∩W).card≤1:=by
         intro hle
         exact ht ((L78_m128 (H:=H) (P:=P) (L78_m56 hn h) h₁).mpr ⟨hj.2,hle⟩)
       unfold m
       exact_mod_cast (show 1≤(pairs U∩W).card by omega)
     _≤_:=sum_le_sum_of_subset_of_nonneg
       (fun _ he=>Finset.mem_sdiff.mpr
         ⟨hs' (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩)
       (fun _ _ _=>Nat.cast_nonneg _)
 apply le_trans _ (L78_m125 hn h u hp hr)
 calc
   _≤∑ U∈X\T,∑ f∈inside H∪W,∑ e∈W,
       if e≠f∧e∪f⊆U then (1:ℝ) else 0:=by
     apply sum_le_sum
     intro U hu
     obtain ⟨hx,ht⟩:=Finset.mem_sdiff.mp hu
     exact L78_m129 (P:=P) (H:=H) (L78_m56 hn h) hx ht
   _≤_:=sum_le_sum_of_subset_of_nonneg
     (fun _ he=>(Finset.mem_sdiff.mp he).1) (fun _ _ _=>
       sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split_ifs <;> norm_num)
lemma L78_m131 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let D:ℝ:=M.choose c
   let m:=∑ U∈T,((pairs U∩W).card:ℝ)
   0≤(T.card:ℝ)∧(T.card:ℝ)≤(J.card:ℝ)∧(J.card:ℝ)≤D∧
   (J.card:ℝ) - (T.card:ℝ)≤D*powN n (-14/10)∧
   D - (J.card:ℝ)≤D*powN n (-45/100)∧
   0≤ m∧0≤D*((W.card:ℝ)*d c/d M) - m∧
   D*((W.card:ℝ)*d c/d M) - m≤D*powN n (-14/10):=by
 intro c W J T D m
 let X:=R.powersetCard c
 have hj:J⊆X:=filter_subset _ _
 have ht:T⊆J:=filter_subset _ _
 have hs:T⊆X:=fun _ hh=>hj (ht hh)
 have hf:W⊆pairs R:=fun _ he=>(Finset.mem_sdiff.mp ((L78_m19 hp H).2 he)).1
 have hm:2≤R.card:=by
   rw [hr]
   have hM:(85:ℝ)*n≤100*(M:ℝ):=by exact_mod_cast u.params.1
   exact_mod_cast (show (2:ℝ)≤M by linarith [(L78_m36 hn).2])
 have he:=L78_m118 R W hf (L78_m56 hn h).le hm
 rw [hr] at he
 have he':D*((W.card:ℝ)*d c/d M) - m=
     ∑ U∈X\T,((pairs U∩W).card:ℝ):=by
   apply sub_eq_iff_eq_add.mpr
   unfold m
   rw [sum_sdiff hs]
   exact he.symm
 obtain ⟨hl,hu⟩:=L78_m130 hn h u hp hr
 refine ⟨by positivity,by exact_mod_cast card_le_card ht,?_,hl.trans hu,
   L78_m127 hn h u hr,?_,?_,?_⟩
 · have hh:=card_le_card hj
   unfold X at hh
   rw [card_powersetCard,hr] at hh
   unfold D
   exact_mod_cast hh
 · exact sum_nonneg fun _ _=>Nat.cast_nonneg _
 · rw [he']
   exact sum_nonneg fun _ _=>Nat.cast_nonneg _
 rw [he']
 exact hu
lemma L78_m132 {L₀:ℕ} {g:ℕ→Block n}
   (hg:∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+T.card∧g j=U):
   let h (j:ℕ):=g (L₀+j)
   (range T.card).image h=T∧Set.InjOn h ↑(range T.card):=by
 intro h
 have he:(range T.card).image h=T:=by
   ext U
   rw [mem_image,hg]
   constructor
   · rintro ⟨j,hj,hj'⟩
     have hj₁:=mem_range.mp hj
     exact ⟨L₀+j,Nat.le_add_right _ _,Nat.add_lt_add_left hj₁ _,hj'⟩
   rintro ⟨j,hj,hj',rfl⟩
   refine ⟨j-L₀,mem_range.mpr (by omega),?_⟩
   unfold h
   rw [Nat.add_sub_of_le hj]
 have hi:Set.InjOn h ↑(range T.card):=
   card_image_iff.mp (by rw [he,card_range])
 exact ⟨he,hi⟩
lemma L78_m133 {L₀:ℕ} {g:ℕ→Block n}
   (hg:∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+T.card∧g j=U)
   (f:Block n→ℝ):
   (∑ j∈range T.card,f (g (L₀+j)))=∑ U∈T,f U:=by
 obtain ⟨he,hi⟩:=L78_m132 hg
 exact (sum_image (f:=f) hi).symm.trans (by rw [he])
lemma L78_m134 {x:ℝ} {d m:ℕ} (hm:m≤1) (hd:1≤d):
   let p:=exp x/(1+exp x)
   p^(d-m)=p^d*(1+exp (-x)*(m:ℝ)):=by
 intro p
 have he:p*(1+exp (-x))=1:=by
   unfold p
   rw [Real.exp_neg]
   have hp:=Real.exp_pos x
   field_simp
   ring
 rcases (show m=0∨m=1 by omega) with rfl | rfl
 · simp
 rw [Nat.cast_one,mul_one]
 calc
   _=p^(d-1)*(p*(1+exp (-x))):=by rw [he,mul_one]
   _=_:=by rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hd]
lemma L78_m135 {c:ℕ}
   (hc:2<c) (x a:ℝ):
   let J:=clean c H R
   let F:=pairs U\(W∪inside H)
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   U∈J→allOn q (insert U F)=(1-exp (-a)) *
     (exp x/(1+exp x))^F.card:=by
 intro J F p q hj
 have hh:=hj
 simp only [J,clean,mem_filter,mem_powersetCard] at hh
 obtain ⟨⟨hs,hc'⟩,hd⟩:=hh
 have hF:F=pairs U\W:=by
   ext e
   simp only [F,Finset.mem_sdiff,mem_union]
   exact ⟨fun he=>⟨he.1,fun hw=>he.2 (.inl hw)⟩,fun he=>
     ⟨he.1,fun h=>h.elim he.2 (disjoint_left.mp hd he.1)⟩⟩
 have hn:U∉F:=by
   rw [hF]
   intro hh
   have he:=(mem_powersetCard.mp (Finset.mem_sdiff.mp hh).1).2
   omega
 have h₂ (e:Block n) (he:e∈F):q e=exp x/(1+exp x):=by
   rw [hF] at he
   have hu:=(Finset.mem_sdiff.mp he).1
   obtain ⟨he',he₂⟩:=mem_powersetCard.mp hu
   have hj':e∉J:=by
     simp only [J,clean,mem_filter,mem_powersetCard]
     intro z
     have hz:=z.1.2
     omega
   have hD:e∈pairs (univ:Block n):=
     mem_powersetCard.mpr ⟨subset_univ _,he₂⟩
   have hf:e∈free H R:=Finset.mem_sdiff.mpr
     ⟨mem_powersetCard.mpr ⟨fun _ hi=>hs (he' hi),he₂⟩,
       disjoint_left.mp hd hu⟩
   simp only [q,if_neg hj',if_pos hD,p,if_pos hf]
 have h₃:q U=1-exp (-a):=if_pos hj
 rw [allOn,prod_insert hn,h₃,prod_congr rfl h₂,prod_const]
lemma L78_m136 {c:ℕ}
   (hc:2<c) (x a:ℝ) (L₀:ℕ) (g:ℕ→Block n):
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F (U:Block n):=pairs U\(W∪inside H)
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   let m:=∑ U∈T,((pairs U∩W).card:ℝ)
   let D:=pwr (c.choose 2)
   (∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+T.card∧g j=U)→
   (∑ j∈range T.card,allOn q (E (L₀+j)))=
     (1-exp (-a))*(2*(exp x/(1+exp x)))^(c.choose 2) *
       ((T.card:ℝ)/D+exp (-x)*(m/D)):=by
 intro J T F p q E m D hg
 let f (U:Block n):=allOn q (insert U (F U))
 let w:=exp x/(1+exp x)
 calc
   _=∑ j∈range T.card,f (g (L₀+j)):=by
     apply sum_congr rfl
     intro j _
     simp only [f,E,if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ j))]
   _=∑ U∈T,f U:=L78_m133 hg f
   _=∑ U∈T,(1-exp (-a))*(w^(c.choose 2) *
       (1+exp (-x)*((pairs U∩W).card:ℝ))):=by
     apply sum_congr rfl
     intro U hU
     have hj:U∈J:=(mem_filter.mp hU).1
     have hm:(pairs U∩W).card≤1:=(mem_filter.mp hU).2.2
     have hh:=hj
     simp only [J,clean,mem_filter,mem_powersetCard] at hh
     obtain ⟨⟨hs,hc'⟩,hd⟩:=hh
     have hF:F U=pairs U\W:=by
       ext e
       simp only [F,Finset.mem_sdiff,mem_union]
       exact ⟨fun he=>⟨he.1,fun hw=>he.2 (.inl hw)⟩,fun he=>
         ⟨he.1,fun h=>h.elim he.2 (disjoint_left.mp hd he.1)⟩⟩
     have h₀:1≤c.choose 2:=Nat.choose_pos hc.le
     have h₁:(F U).card=c.choose 2 - (pairs U∩W).card:=by
       rw [hF]
       have h':=card_sdiff_add_card_inter (pairs U) W
       have h'':(pairs U).card=c.choose 2:=by rw [pairs,card_powersetCard,hc']
       omega
     unfold f
     rw [L78_m135 (W:=W) hc x a hj,h₁,L78_m134 hm h₀]
   _=_:=by
     rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,
       sum_const,nsmul_eq_mul,mul_one,mul_pow]
     have haux (u v a z b d:ℝ) (hd:0<d):
         u*(v*(a+z*b))=u*(d*v)*(a/d+z*(b/d)):=by
       field_simp
     exact haux _ (w^(c.choose 2)) _ _ m D (by unfold D pwr; positivity)
lemma L78_m137 {a t:ℝ} (ha:0≤a) (hat:a≤t) (ht:t≤1/2):
   let u:=1-exp (-a)
   0≤u∧u≤a∧|u-a|≤a*t∧|u-a+a^2/2|≤a*t^2:=by
 intro u
 have h:|-a|≤1:=by rw [abs_neg,abs_of_nonneg ha]; linarith
 have h₀:exp (-a)≤1:=Real.exp_le_one_iff.mpr (by linarith)
 have h₁:=Real.add_one_le_exp (-a)
 have h₂:=Real.abs_exp_sub_one_sub_id_le h
 have h₃:=Real.exp_bound h (by norm_num:0<3)
 norm_num [sum_range_succ,Nat.factorial,abs_of_nonneg ha] at h₃
 unfold u
 refine ⟨by linarith,by linarith,?_,?_⟩
 · rw [show 1 - exp (-a) - a=-(exp (-a)-1- -a) by ring,abs_neg]
   exact h₂.trans (by nlinarith only [mul_le_mul_of_nonneg_left hat ha])
 · rw [abs_le] at h₃ ⊢
   have h₄:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hat 2) ha
   constructor <;> linarith [show 0≤a^3 by positivity]
lemma L78_m138 {x t:ℝ} {D:ℕ} (hx:|x|≤t)
   (hd:(D:ℝ)*|x|≤t) (ht:t≤1/2):
   let X:=(D:ℝ)*x/2
   let v:=(2*(exp x/(1+exp x)))^D
   |X|≤t∧|v-1-X|≤2*t^2∧|v*exp (-x)-1|≤4*t:=by
 intro X v
 let p:=exp x/(1+exp x)
 let z:=(D:ℝ)*log (2*p)
 have hp:0<p:=by unfold p; positivity
 have ht₀:0≤t:=(abs_nonneg _).trans hx
 have hv:v=exp z:=by
   unfold z
   rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
 have hX:|X|≤t/2:=by
   unfold X
   rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg D),abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
   linarith
 have hz:|z - X|≤t^2:=by
   have hh:|log p - (-log 2+x/2)|≤x^2:=
     L78_m22 x (by linarith)
   have he:z - X=(D:ℝ)*(log p - (-log 2+x/2)):=by
     unfold z X
     rw [Real.log_mul (by norm_num) hp.ne']
     ring
   rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg D)]
   apply le_trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
   have h':=mul_le_mul hd hx (abs_nonneg _) ht₀
   rw [mul_assoc,← pow_two,sq_abs] at h'
   exact h'.trans (by linarith)
 have hz':|z|≤t:=by
   have h':=abs_add_le (z-X) X
   rw [sub_add_cancel] at h'
   nlinarith only [h',hz,hX,ht₀,ht]
 rw [hv]
 refine ⟨by linarith,?_,?_⟩
 · have he:=Real.abs_exp_sub_one_sub_id_le (show |z|≤1 by linarith)
   have hs:=pow_le_pow_left₀ (abs_nonneg _) hz' 2
   rw [sq_abs] at hs
   rw [show exp z - 1 - X=(exp z - 1 - z)+(z-X) by ring]
   exact (abs_add_le _ _).trans (by linarith)
 · rw [← Real.exp_add]
   have hs:|z+-x|≤2*t:=by
     apply (abs_add_le _ _).trans
     rw [abs_neg]
     linarith
   exact (Real.abs_exp_sub_one_le (show |z+-x|≤1 by linarith)).trans (by linarith)
lemma L78_m139 {x a t:ℝ} {D:ℕ} (ha:0≤a) (hat:a≤t)
   (hx:|x|≤t) (hd:(D:ℝ)*|x|≤t) (ht:t≤1/2):
   let X:=(D:ℝ)*x/2
   let U:=(1-exp (-a))*(2*(exp x/(1+exp x)))^D
   |X|≤t∧|U-a+a^2/2-a*X|≤4*a*t^2∧|U*exp (-x)-a|≤5*a*t:=by
 intro X U
 let u:=1-exp (-a)
 let v:=(2*(exp x/(1+exp x)))^D
 have ht₀:=ha.trans hat
 obtain ⟨hu,hu',h₁,h₂⟩:=L78_m137 ha hat ht
 obtain ⟨hX,h₃,h₄⟩:=L78_m138 hx hd ht
 change 0≤u at hu
 change u≤a at hu'
 change |u-a|≤a*t at h₁
 change |u-a+a^2/2|≤a*t^2 at h₂
 change |X|≤t at hX
 change |v-1-X|≤2*t^2 at h₃
 change |v*exp (-x)-1|≤4*t at h₄
 refine ⟨hX,?_,?_⟩
 · have hh:U-a+a^2/2-a*X=(u-a+a^2/2)+(u-a)*X+u*(v-1-X):=by
     change u*v-a+a^2/2-a*X=_
     ring
   rw [hh]
   have h₅:|(u-a)*X|≤a*t*t:=by
     rw [abs_mul]
     exact mul_le_mul h₁ hX (abs_nonneg _) (by positivity)
   have h₆:|u*(v-1-X)|≤a*(2*t^2):=by
     rw [abs_mul,abs_of_nonneg hu]
     exact mul_le_mul hu' h₃ (abs_nonneg _) ha
   apply (abs_add_le _ _).trans
   apply le_trans (add_le_add (abs_add_le _ _) h₆)
   linarith only [h₂,h₅]
 · have hh:U*exp (-x)-a=(u-a)+u*(v*exp (-x)-1):=by
     change u*v*exp (-x)-a=_
     ring
   rw [hh]
   apply (abs_add_le _ _).trans
   rw [abs_mul,abs_of_nonneg hu]
   exact (add_le_add h₁ (mul_le_mul hu' h₄ (abs_nonneg _) ha)).trans (by linarith)
lemma L78_m140 {V A C m w δ a X U e:ℝ} (hδ:0≤δ) (hδ':δ≤1)
   (ha:0≤a) (ha':a≤δ^2) (hw:w≤δ^2)
   (hC:0≤C) (hA:C≤A) (hV:A≤V)
   (h₁:A - C≤V*δ^3) (h₂:V - A≤V*δ)
   (hm:0≤ m) (hm':0≤V*w - m) (h₃:V*w - m≤V*δ^3)
   (hX:|X|≤δ^2) (hU:|U-a+a^2/2-a*X|≤4*a*(δ^2)^2)
   (he:|U*e-a|≤5*a*δ^2):
   |U*(C+e*m) - (a*A - a^2*V/2+a*V*(w+X))|≤15*(a*V)*δ^3:=by
 have hv:=hC.trans (hA.trans hV)
 have hc:=hA.trans hV
 have hm₀:m≤V*δ^2:=by linarith [mul_le_mul_of_nonneg_left hw hv]
 have hδ₃:δ^3≤δ:=by
   have hh:=pow_le_pow_of_le_one hδ hδ' (by norm_num:1≤3)
   rwa [pow_one] at hh
 have hc₀:V-C≤2*V*δ:=by linarith [mul_le_mul_of_nonneg_left hδ₃ hv]
 let B:=a*V*δ^3
 have hB:a*V*δ^4≤B:=by
   unfold B
   exact mul_le_mul_of_nonneg_left
     (pow_le_pow_of_le_one hδ hδ' (by norm_num)) (by positivity)
 have h₄:|(U-a+a^2/2-a*X)*C|≤4*B:=by
   rw [abs_mul,abs_of_nonneg hC]
   apply le_trans (mul_le_mul hU hc hC (by positivity))
   linarith only [hB]
 have h₅:|a*(C-A)|≤B:=by
   rw [abs_mul,abs_of_nonneg ha,abs_of_nonpos (by linarith:C-A≤0)]
   unfold B
   linarith only [mul_le_mul_of_nonneg_left h₁ ha]
 have h₆:|(a^2/2-a*X)*(V-C)|≤4*B:=by
   have hh:|a^2/2-a*X|≤2*a*δ^2:=by
     rw [abs_le] at hX ⊢
     have h:=mul_le_mul_of_nonneg_left ha' ha
     have h':=mul_le_mul_of_nonneg_left hX.1 ha
     have h'':=mul_le_mul_of_nonneg_left hX.2 ha
     constructor <;> linarith [sq_nonneg a]
   rw [abs_mul,abs_of_nonneg (by linarith:0≤V-C)]
   apply le_trans (mul_le_mul hh hc₀ (by linarith) (by positivity))
   unfold B
   exact le_of_eq (by ring)
 have h₇:|(U*e-a)*m|≤5*B:=by
   rw [abs_mul,abs_of_nonneg hm]
   apply le_trans (mul_le_mul he hm₀ hm (by positivity))
   linarith only [hB]
 have h₈:|a*(m-V*w)|≤B:=by
   rw [abs_mul,abs_of_nonneg ha,abs_of_nonpos (by linarith:m-V*w≤0)]
   unfold B
   linarith only [mul_le_mul_of_nonneg_left h₃ ha]
 rw [abs_le] at h₄ h₅ h₆ h₇ h₈ ⊢
 unfold B at h₄ h₅ h₆ h₇ h₈
 constructor <;> linarith only [h₄,h₅,h₆,h₇,h₈]
lemma L78_m141 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) {x:ℝ} (hx:|x|≤L n^6/n):
   let c:=b-1
   let W:=inside P\inside H
   let δ:=powN n (-4/10)
   |x|≤δ^2∧d c*|x|≤δ^2∧(W.card:ℝ)*d c/d M≤δ^2:=by
 intro c W δ
 have hnp:=L78_m38 hn
 obtain ⟨hw,hd⟩:=L78_m68 hn h u hp
 have hd':d c≤powN n (1/1000):=by
   change 2*d c≤_ at hd
   linarith [(L78_m54 c).2.1]
 have hd₂:δ^2=powN n (-8/10):=(L78_m107 hn).2.2.1
 have hx':=hx.trans (L78_m62 hn).1
 rw [hd₂]
 refine ⟨hx'.trans (L78_m50 hn (by norm_num)),?_,?_⟩
 · apply le_trans (mul_le_mul hd' hx' (abs_nonneg _) (L78_m47 _ _))
   rw [L78_m51 hn]
   exact L78_m50 hn (by norm_num)
 obtain ⟨hl,hp'⟩:=L78_m55 hn u
 rw [div_le_iff₀ hp']
 apply le_trans (mul_le_mul hw hd' (L78_m54 c).2.1 (L78_m47 _ _))
 apply le_trans _ (mul_le_mul_of_nonneg_left hl (L78_m47 _ _))
 have h₄:4≤powN n (1/1000):=L78_m65 hn (by norm_num)
 rw [L78_m51 hn,← mul_div_assoc,le_div_iff₀ (by norm_num:(0:ℝ)<4)]
 apply le_trans (mul_le_mul_of_nonneg_left h₄ (L78_m47 _ _))
 have h₂:(n:ℝ)^2=powN n 2:=by
   unfold powN
   exact (Real.rpow_two _).symm
 rw [h₂,L78_m51 hn,L78_m51 hn]
 exact L78_m50 hn (by norm_num)
lemma L78_m142 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let D:=pwr (c.choose 2)
   let V:=nu M c
   let A:=(J.card:ℝ)/D
   let C:=(T.card:ℝ)/D
   let m:=(∑ U∈T,((pairs U∩W).card:ℝ))/D
   let w:=(W.card:ℝ)*d c/d M
   let δ:=powN n (-4/10)
   0≤C∧C≤A∧A≤V∧A-C≤V*δ^3∧V-A≤V*δ∧
     0≤ m∧0≤V*w-m∧V*w-m≤V*δ^3:=by
 intro c W J T D V A C m w δ
 have hD:0<D:=by unfold D pwr; positivity
 have hV:V=(M.choose c:ℝ)/D:=by
   unfold V nu d D pwr
   rw [Real.rpow_neg zero_le_two,Real.rpow_natCast,div_eq_mul_inv]
 have h₃:δ^3=powN n (-12/10):=(L78_m107 hn).2.2.2.2.1
 obtain ⟨hc,ht,hj,h₁,h₂,hm,hl,hu⟩:=L78_m131 hn h u hp hr
 have hδ:(M.choose c:ℝ)*powN n (-14/10)≤(M.choose c:ℝ)*δ^3:=by
   rw [h₃]
   exact mul_le_mul_of_nonneg_left (L78_m50 hn (by norm_num)) (by positivity)
 have hδ':(M.choose c:ℝ)*powN n (-45/100)≤(M.choose c:ℝ)*δ:=
   mul_le_mul_of_nonneg_left (L78_m50 hn (by norm_num)) (by positivity)
 unfold C A m
 rw [hV]
 refine ⟨div_nonneg hc hD.le,div_le_div_of_nonneg_right ht hD.le,
   div_le_div_of_nonneg_right hj hD.le,?_,?_,div_nonneg hm hD.le,?_,?_⟩
 · rw [← sub_div,div_mul_eq_mul_div]
   exact div_le_div_of_nonneg_right (h₁.trans hδ) hD.le
 · rw [← sub_div,div_mul_eq_mul_div]
   exact div_le_div_of_nonneg_right (h₂.trans hδ') hD.le
 · rw [div_mul_eq_mul_div,← sub_div]
   exact div_nonneg hl hD.le
 rw [div_mul_eq_mul_div,← sub_div,div_mul_eq_mul_div]
 exact div_le_div_of_nonneg_right (hu.trans hδ) hD.le
lemma L78_m143 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
   {x a:ℝ} (hx:|x|≤L n^6/n)
   (ha:0≤a) (ha':a≤powN n (-8/10))
   (hav:a*nu M (b-1)≤2*n) (L₀:ℕ) (g:ℕ→Block n):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F (U:Block n):=pairs U\(W∪inside H)
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   let A:=(J.card:ℝ)/pwr (c.choose 2)
   let V:=nu M c
   let w:=(W.card:ℝ)*d c/d M
   (∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+T.card∧g j=U)→
   |(∑ j∈range T.card,allOn q (E (L₀+j))) -
     (a*A - a^2*V/2+a*V*(w+d c*x/2))|≤eps n/100:=by
 intro c W J T F p q E A V w hg
 let δ:=powN n (-4/10)
 obtain ⟨hδ,hδ',hd,hsmall,_,he⟩:=L78_m107 hn
 have ha₂:a≤δ^2:=ha'.trans hd.symm.le
 obtain ⟨hx',hx'',hw⟩:=L78_m141 hn h u hp hx
 obtain ⟨hC,hA,hV,h₁,h₂,hm,hm',h₃⟩:=L78_m142 hn h u hp hr
 obtain ⟨hX,hU,hu⟩:=L78_m139 (D:=c.choose 2) ha ha₂ hx' hx'' hsmall
 have hh:=L78_m140 hδ hδ' ha ha₂ hw hC hA hV h₁ h₂ hm hm' h₃ hX hU hu
 have heq:=L78_m136 (R:=R) (W:=W) (H:=H) (L78_m56 hn h) x a L₀ g hg
 change (∑ j∈range T.card,allOn q (E (L₀+j)))=_ at heq
 rw [heq]
 apply hh.trans
 exact le_trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left hav (by norm_num:(0:ℝ)≤15)) (by positivity)) he
lemma L78_m144 (hn:cutoff≤n) (h:Dense n b y)
   (hm:margin y) (u:Batch n b k y H M K r)
   (l:ℕ) (hl:l=1∨l=2):
   let V:=nu M (b-1)
   let B:ℝ:=r (b-1)
   let q:=if y≤46/100 then B/V else 0
   ((l:ℝ)*q)*V≤2*n:=by
 intro V B q
 have hp:=L78_m38 hn
 have hv:0<V:=lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) (L78_m49 hn h hm u).1
 have hz:(l:ℝ)≤2:=by rcases hl with rfl|rfl <;> norm_num
 rw [mul_assoc]
 unfold q
 split
 · rw [div_mul_cancel₀ _ hv.ne']
   exact mul_le_mul hz (L78_m58 hn h u).1 (by unfold B; positivity) (by norm_num)
 rw [zero_mul,mul_zero]
 positivity
lemma L78_m145 {x a:ℝ} {D:ℕ} (ha:0≤a) (hx:|x|≤1/2)
   (hd:(D:ℝ)*|x|≤1/2):
   (1-exp (-a))*(exp x/(1+exp x))^D≤2*a*(1/pwr D):=by
 let p:=exp x/(1+exp x)
 have hh:=L78_m138 hx hd le_rfl
 have h₁:|(D:ℝ)*x/2|≤1/2:=hh.1
 have h₂:|(2*p)^D-1-(D:ℝ)*x/2|≤2*(1/2)^2:=hh.2.1
 rw [abs_le] at h₁ h₂
 have hv:(2*p)^D≤2:=by linarith
 have hp:0<p:=by unfold p; positivity
 have hu:1-exp (-a)≤a:=by linarith [Real.add_one_le_exp (-a)]
 calc
   _≤a*p^D:=mul_le_mul_of_nonneg_right hu (by positivity)
   _≤_:=by
     rw [pwr,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
     rw [mul_assoc,mul_comm (p^D),← mul_pow,mul_comm (2:ℝ) a]
     exact mul_le_mul_of_nonneg_left hv ha
lemma L78_m146 {c:ℕ}
   (hc:2<c) {x a:ℝ} (ha:0≤a) (hx:|x|≤1/2)
   (hd:d c*|x|≤1/2) (hj:U∈clean c H R):
   let F:=pairs U\(W∪inside H)
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈clean c H R then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   allOn q (insert U F)≤2*a*fair F:=by
 intro F p q
 have hD:(F.card:ℝ)≤d c:=by
   have hh:=card_le_card (show F⊆pairs U from sdiff_subset)
   rw [pairs,card_powersetCard,(mem_powersetCard.mp
     (mem_filter.mp hj).1).2] at hh
   exact Nat.cast_le.mpr hh
 rw [L78_m135 (W:=W) hc x a hj]
 exact L78_m145 ha hx ((mul_le_mul_of_nonneg_right hD (abs_nonneg x)).trans hd)
lemma L78_m147 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r)
   {x a:ℝ} (hx:|x|≤L n^6/n) (ha:0≤a) (L₀ m:ℕ) (g:ℕ→Block n):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧1<(pairs U∩W).card)
   let F (U:Block n):=pairs U\(W∪inside H)
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   (∀ U,U∈T↔∃ j,L₀+m≤j∧j<L₀+m+T.card∧g j=U)→
   (∑ j∈range T.card,allOn q (E (L₀+m+j)))≤
     2*a*(∑ U∈T,fair (F U)):=by
 intro c W J T F p q E hg
 let f (U:Block n):=allOn q (insert U (F U))
 obtain ⟨hx',hx'',_⟩:=L78_m141 hn h u hp hx
 have ht:=(L78_m107 hn).2.2.2.1
 calc
   _=∑ j∈range T.card,f (g (L₀+m+j)):=by
     apply sum_congr rfl
     intro j _
     simp only [f,E,if_neg (show ¬ L₀+m+j<L₀ by omega)]
   _=∑ U∈T,f U:=L78_m133 hg f
   _≤_:=by
     rw [mul_sum]
     apply sum_le_sum
     intro U hu
     have hj:U∈J:=(mem_filter.mp hu).1
     exact L78_m146 (W:=W) (L78_m56 hn h) ha (hx'.trans ht) (hx''.trans ht) hj
lemma L78_m148 (hn:cutoff≤n) {a V:ℝ}
   (ha':a≤powN n (-8/10)) (hav:a*V≤2*n):
   2*(2*a*(V*powN n (-14/10)+powN n (7/10)))≤eps n/100:=by
 have h₁:=mul_le_mul_of_nonneg_right hav
   (show 0≤powN n (-14/10) by unfold powN; positivity)
 have h₂:=mul_le_mul_of_nonneg_right ha'
   (show 0≤powN n (7/10) by unfold powN; positivity)
 have h₃:(n:ℝ)*powN n (-14/10)≤powN n (-1/10):=by
   rw [L78_m114 n,L78_m51 hn]
   exact L78_m50 hn (by norm_num)
 rw [L78_m51 hn] at h₂
 have h₄:=h₂.trans (L78_m50 hn (by norm_num:(-8:ℝ)/10+7/10≤-1/10))
 apply le_trans (show 2*(2*a*(V*powN n (-14/10)+powN n (7/10)))≤
   12*powN n (-1/10) by linarith only [h₁,h₃,h₄])
 have h₅:12≤powN n (1/1000):=L78_m65 hn (by norm_num)
 apply le_trans (mul_le_mul_of_nonneg_right h₅ (L78_m47 _ _))
 rw [L78_m51 hn]
 exact (L78_m50 hn (by norm_num)).trans (L78_m53 hn)
lemma L78_m149 {c:ℕ} {R₀:Block n} {c₀:ℕ}
   (hp:P∈shapes R₀ K c₀ r)
   (hc:0<c) (hu:U∈R.powersetCard c):
   let s:=∑ V∈P,((U∩V).card - 1)
   let B (x:Fin n):=(P.filter (fun V=>x∈V)).biUnion id
   s≤c∧∃ X∈R.powersetCard (c-s),∃ Z∈(X.biUnion B).powersetCard s,
     X∪Z=U:=by
 intro s B
 obtain ⟨hs,hc'⟩:=mem_powersetCard.mp hu
 have hh:=L78_m17 hp
 have hd:=hh.1.1
 obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
 let f (V:Block n):=if h:(U∩V).Nonempty then h.choose else x
 let A (V:Block n):=(U∩V).erase (f V)
 let Z:=P.biUnion A
 let X:=U\Z
 have hf (V:Block n) (h:(U∩V).Nonempty):f V∈U∩V:=by
   simp only [f,dif_pos h]
   exact h.choose_spec
 have hA (V:Block n) {v:Fin n} (hv:v∈A V):v∈U∧v∈V:=
   mem_inter.mp (mem_erase.mp hv).2
 have hZ:Z⊆U:=by
   intro v hv
   obtain ⟨V,_,hv'⟩:=mem_biUnion.mp hv
   exact (hA V hv').1
 have hcard:Z.card=s:=by
   have ha:(P:Set (Block n)).PairwiseDisjoint A:=by
     intro V hV W hW hne
     exact disjoint_left.mpr fun v hv hw=>
       disjoint_left.mp (hd hV hW hne) (hA V hv).2 (hA W hw).2
   unfold Z s
   rw [card_biUnion ha]
   apply sum_congr rfl
   intro V _
   unfold A
   by_cases h:(U∩V).Nonempty
   · exact card_erase_of_mem (hf V h)
   rw [not_nonempty_iff_eq_empty.mp h]
   simp
 have hX:X∈R.powersetCard (c-s):=by
   apply mem_powersetCard.mpr
   refine ⟨fun _ h=>hs (Finset.mem_sdiff.mp h).1,?_⟩
   rw [card_sdiff_of_subset hZ,hcard,hc']
 have hcover:Z⊆X.biUnion B:=by
   intro v hv
   obtain ⟨V,hV,hv'⟩:=mem_biUnion.mp hv
   obtain ⟨hu',hv₁⟩:=hA V hv'
   have hfv:=mem_inter.mp (hf V ⟨v,mem_inter.mpr ⟨hu',hv₁⟩⟩)
   have hfx:f V∈X:=by
     refine Finset.mem_sdiff.mpr ⟨hfv.1,?_⟩
     intro hz
     obtain ⟨W,hW,hw⟩:=mem_biUnion.mp hz
     by_cases he:W=V
     · subst W
       exact (mem_erase.mp hw).1 rfl
     exact disjoint_left.mp (hd hW hV he) (hA W hw).2 hfv.2
   exact mem_biUnion.mpr ⟨f V,hfx,mem_biUnion.mpr
     ⟨V,mem_filter.mpr ⟨hV,hfv.2⟩,hv₁⟩⟩
 have hle:=card_le_card hZ
 rw [hcard,hc'] at hle
 exact ⟨hle,X,hX,Z,mem_powersetCard.mpr ⟨hcover,hcard⟩,
   sdiff_union_of_subset hZ⟩
lemma L78_m150 {c:ℕ} {R₀:Block n} {c₀:ℕ}
   (hp:P∈shapes R₀ K c₀ r)
   (hcc:c₀≤c) (X:Block n) (hx:X.card≤c):
   let B (x:Fin n):=(P.filter (fun V=>x∈V)).biUnion id
   (X.biUnion B).card≤c*c:=by
 intro B
 have hh:=L78_m17 hp
 obtain ⟨⟨hd,_,_,hs⟩,_⟩:=hh
 have hB (x:Fin n):(B x).card≤c:=by
   let Y:=P.filter (fun V=>x∈V)
   have hy:Y.card≤1:=by
     apply card_le_one.mpr
     intro V hv W hw
     obtain ⟨hV,hv'⟩:=mem_filter.mp hv
     obtain ⟨hW,hw'⟩:=mem_filter.mp hw
     by_contra hne
     exact disjoint_left.mp (hd hV hW hne) hv' hw'
   apply le_trans card_biUnion_le
   calc
     _≤∑ _V∈Y,c:=sum_le_sum fun V hV=>(hs V (mem_filter.mp hV).1).2.trans hcc
     _≤c:=by
       simp only [sum_const,smul_eq_mul]
       exact (Nat.mul_le_mul_right c hy).trans (by simp)
 apply le_trans card_biUnion_le
 calc
   _≤∑ _x∈X,c:=sum_le_sum fun x _=>hB x
   _≤_:=by simpa using Nat.mul_le_mul_right c hx
lemma L78_m151 {c:ℕ} {R₀:Block n} {c₀:ℕ}
   (hp:P∈shapes R₀ K c₀ r)
   (hcc:c₀≤c) (hc:0<c) (s:ℕ):
   ((R.powersetCard c).filter (fun U=>(∑ V∈P,((U∩V).card-1))=s)).card≤
     R.card.choose (c-s)*(c*c)^s:=by
 let B (x:Fin n):=(P.filter (fun V=>x∈V)).biUnion id
 let A (X:Block n):=((X.biUnion B).powersetCard s).image (fun Z=>X∪Z)
 let Y:=R.powersetCard (c-s)
 have hs:(R.powersetCard c).filter (fun U=>(∑ V∈P,((U∩V).card-1))=s)⊆
     Y.biUnion A:=by
   intro U hu
   obtain ⟨hh,he⟩:=mem_filter.mp hu
   have h:=(L78_m149 hp hc hh).2
   rw [he] at h
   obtain ⟨X,hX,Z,hZ,hU⟩:=h
   exact mem_biUnion.mpr ⟨X,hX,mem_image.mpr ⟨Z,hZ,hU⟩⟩
 apply le_trans ((card_le_card hs).trans card_biUnion_le)
 calc
   _≤∑ _X∈Y,(c*c)^s:=by
     apply sum_le_sum
     intro X hX
     have hc':=(mem_powersetCard.mp hX).2
     have hx:=L78_m150 hp hcc X (by omega)
     unfold A
     apply le_trans card_image_le
     rw [card_powersetCard]
     exact (Nat.choose_le_choose s hx).trans (Nat.choose_le_pow _ _)
   _=_:=by simp [Y,card_powersetCard]
lemma L78_m152 {c:ℕ} (hp:P∈shapes R K c r):
   (pairs U∩inside P).card=∑ V∈P,(U∩V).card.choose 2:=by
 have hh:=L78_m17 hp
 have hd:=hh.1.1
 let A (V:Block n):=pairs (U∩V)
 have he:pairs U∩inside P=P.biUnion A:=by
   ext e
   simp only [inside,A,mem_biUnion,mem_inter,pairs,mem_powersetCard]
   constructor
   · rintro ⟨⟨hU,hc⟩,V,hV,hs,_⟩
     exact ⟨V,hV,fun _ h=>mem_inter.mpr ⟨hU h,hs h⟩,hc⟩
   rintro ⟨V,hV,hs,hc⟩
   exact ⟨⟨fun _ h=>(mem_inter.mp (hs h)).1,hc⟩,
     V,hV,fun _ h=>(mem_inter.mp (hs h)).2,hc⟩
 have ha:(P:Set (Block n)).PairwiseDisjoint A:=by
   intro V hV W hW hne
   apply disjoint_left.mpr
   intro e he hf
   obtain ⟨h₁,h₂⟩:=mem_powersetCard.mp he
   obtain ⟨v,hv⟩:=card_pos.mp (show 0<e.card by omega)
   exact disjoint_left.mp (hd hV hW hne) (mem_inter.mp (h₁ hv)).2
     (mem_inter.mp ((mem_powersetCard.mp hf).1 hv)).2
 rw [he,card_biUnion ha]
 simp only [A,pairs,card_powersetCard]
lemma L78_m153 {c:ℕ} (hp:P∈shapes R K c r)
   (hsmall:∀ V∈P,4*(U∩V).card≤3*c):
   let m:=(pairs U∩inside P).card
   let s:=∑ V∈P,((U∩V).card - 1)
   1< m→2≤ s∧8*m≤(s-2)*(3*c+8)+24:=by
 intro m s hm
 have hB (d:ℕ) (hd:∀ V∈P,4*(U∩V).card≤d):8*m≤ s*d:=by
   unfold m s
   rw [L78_m152 hp,mul_sum,sum_mul]
   apply sum_le_sum
   intro V hv
   let i:=(U∩V).card
   have hh:=Nat.choose_succ_right_eq i 1
   rw [Nat.choose_one_right] at hh
   have he:4*i≤d:=hd V hv
   change 8*i.choose 2≤(i-1)*d
   nlinarith only [hh,Nat.mul_le_mul_left (i-1) he]
 have h₁:=hB (3*c) hsmall
 have h₂:=hB (4*(s+1)) (by
   intro V hv
   have hh:(U∩V).card - 1≤ s:=
     single_le_sum (f:=fun V=>(U∩V).card - 1) (fun i _=>Nat.zero_le _) hv
   omega)
 have hs:2≤ s:=by
   by_contra h
   have hh:s=0∨s=1:=by omega
   rcases hh with he|he <;> rw [he] at h₂ <;> omega
 refine ⟨hs,?_⟩
 have he:s-2+2=s:=Nat.sub_add_cancel hs
 by_cases hle:4*(s+1)≤3*c
 · nlinarith only [he,h₂,Nat.mul_le_mul_left (s-2) hle,
     congrArg (fun i=>i*s) he]
 nlinarith only [he,h₁,congrArg (fun i=>i*c) he,show 3*c<4*(s+1) by omega]
lemma L78_m154 {c:ℕ}
   (hp:P∈shapes R K c r) (hv:V∈P)
   (hd:Disjoint (pairs U) (inside H)):
   let W:=inside P\inside H
   (U∩V).card*(U\V).card≤(pairs U\(W∪inside H)).card:=by
 intro W
 have hh:=L78_m17 hp
 have hdis:=hh.1.1
 rw [← card_product]
 apply card_le_card_of_injOn (fun p=>{p.1,p.2})
 · intro p h
   obtain ⟨h₁,h₂⟩:=mem_product.mp h
   obtain ⟨hx,hx'⟩:=mem_inter.mp h₁
   obtain ⟨hy,hy'⟩:=Finset.mem_sdiff.mp h₂
   have hne:p.1≠p.2:=fun he=>hy' (he ▸ hx')
   have hm:({p.1,p.2}:Block n)∈pairs U:=mem_powersetCard.mpr
     ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,card_pair hne⟩
   apply Finset.mem_sdiff.mpr
   refine ⟨hm,?_⟩
   intro h'
   have hw:=(mem_union.mp h').resolve_right (disjoint_left.mp hd hm)
   obtain ⟨Z,hZ,hz⟩:=mem_biUnion.mp (Finset.mem_sdiff.mp hw).1
   have hs:=(mem_powersetCard.mp hz).1
   by_cases he:Z=V
   · subst Z
     exact hy' (hs (by simp))
   exact disjoint_left.mp (hdis hZ hv he) (hs (by simp)) hx'
 intro p h q h' he
 obtain ⟨h₁,h₂⟩:=mem_product.mp h
 obtain ⟨h₃,h₄⟩:=mem_product.mp h'
 have hx:=(mem_inter.mp h₁).2
 have hy:=(Finset.mem_sdiff.mp h₂).2
 have hx':=(mem_inter.mp h₃).2
 have hy':=(Finset.mem_sdiff.mp h₄).2
 change ({p.1,p.2}:Block n)={q.1,q.2} at he
 have h₅:p.1∈({q.1,q.2}:Block n):=by rw [← he]; simp
 have h₆:p.2∈({q.1,q.2}:Block n):=by rw [← he]; simp
 simp only [mem_insert,mem_singleton] at h₅ h₆
 exact Prod.ext (h₅.resolve_right (fun h=>hy' (h ▸ hx)))
   (h₆.resolve_left (fun h=>hy (h.symm ▸ hx')))
lemma L78_m155 {c:ℕ} (hp:P∈shapes R K c r):
   K≤n:=by
 have hh:=L78_m17 hp
 obtain ⟨⟨hd,hu,hk,hs⟩,_⟩:=hh
 have he:R.card=∑ V∈P,V.card:=by
   rw [← hu]
   exact card_biUnion (t:=id) hd
 have hr:R.card≤n:=by simpa using card_le_univ R
 apply le_trans _ hr
 rw [he]
 calc
   _=∑ _V∈P,(1:ℕ):=by simp [hk]
   _≤_:=sum_le_sum fun V hv=>(hs V hv).1
lemma L78_m156 (f:Block n→ℝ) (A:ℕ→Fam n)
   (v:ℕ→ℝ) (k:ℕ) (hv:∀ i,0≤v i)
   (h:∀ U∈T,∃ i∈range k,U∈A i∧f U≤v i)
   {b:ℝ} (hb:∀ i∈range k,((A i).card:ℝ)*v i≤b):
   (∑ U∈T,f U)≤(k:ℝ)*b:=by
 calc
   _≤∑ U∈T,∑ i∈range k,if U∈A i then v i else 0:=by
     apply sum_le_sum
     intro U hU
     obtain ⟨i,hi,hu,hle⟩:=h U hU
     apply le_trans _ (single_le_sum (f:=fun j=>if U∈A j then v j else 0)
       (fun j _=>by split_ifs; exact hv j; exact le_rfl) hi)
     rw [if_pos hu]
     exact hle
   _≤∑ _i∈range k,b:=by
     rw [sum_comm]
     apply sum_le_sum
     intro i hi
     rw [← sum_filter,sum_const,nsmul_eq_mul]
     apply le_trans _ (hb i hi)
     have hs:T.filter (fun U=>U∈A i)⊆A i:=fun _ hu=>(mem_filter.mp hu).2
     exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) (hv i)
   _=_:=by simp
lemma L78_m157 (hn:cutoff≤n) (h:Dense n b y) {j:ℕ}
   (hj:3*(b-1)<4*j):
   powN n (14/10)≤pwr j:=by
 have hnp:=L78_m38 hn
 have hl:0<log 2:=Real.log_pos (by norm_num)
 have hh:3*((b-1:ℕ):ℝ)<4*(j:ℝ):=by exact_mod_cast hj
 have hg:=(L78_m42 hn h).2.2
 unfold powN pwr at hg ⊢
 rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow hnp] at hg ⊢
 linarith only [hg,mul_lt_mul_of_pos_right hh hl,Real.log_nonneg
   (show 1≤(n:ℝ) from L78_m37 hn)]
lemma L78_m158 :
   pairs U∩pairs X=pairs (U∩X):=by
 ext e
 simp only [pairs,mem_powersetCard,mem_inter]
 exact ⟨fun h=>⟨fun _ he=>mem_inter.mpr ⟨h.1.1 he,h.2.1 he⟩,h.1.2⟩,
   fun h=>⟨⟨fun _ he=>(mem_inter.mp (h.1 he)).1,h.2⟩,
     ⟨fun _ he=>(mem_inter.mp (h.1 he)).2,h.2⟩⟩⟩
lemma L78_m159 (hn:cutoff≤n) (h:Dense n b y) {m s t:ℕ}
   (hm:8*m≤(s-t)*(3*(b-1)+24)+80):
   pwr m≤1024*powN n (8/10)^(s-t):=by
 have hnp:=L78_m38 hn
 have hl:0<log 2:=Real.log_pos (by norm_num)
 have he:L n*log 2=log n:=div_mul_cancel₀ _ hl.ne'
 have h₁:=mul_le_mul_of_nonneg_right
   ((Nat.cast_le.mpr (Nat.sub_le b 1)).trans (L78_m42 hn h).2.1) hl.le
 have h₂:(3*((b-1:ℕ):ℝ)+24)*log 2≤8*(8/10)*log n:=by
   have hh:=mul_le_mul_of_nonneg_right (show 60≤L n by linarith [(L78_m36 hn).1]) hl.le
   linarith only [he,h₁,hh]
 have h₃:8*(m:ℝ)≤((s-t:ℕ):ℝ)*(3*((b-1:ℕ):ℝ)+24)+80:=by exact_mod_cast hm
 unfold pwr powN
 rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
   Real.log_mul (by norm_num) (by positivity),show (1024:ℝ)=2^10 by norm_num,Real.log_pow,
   Real.log_pow,Real.log_rpow hnp]
 push_cast
 linarith only [mul_le_mul_of_nonneg_right h₃ hl.le,
   mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (s-t))]
lemma L78_m160 (hn:cutoff≤n) (h:Dense n b y) {s t:ℕ}
   (ht:t≤3) (hs:t≤ s):
   powN n (-999/1000)^s*(1024*powN n (8/10)^(s-t))≤
     powN n (4/1000-(t:ℝ)):=by
 have hnp:=L78_m38 hn
 have h₁:=(L78_m113 hn h).2.2.2.2
 apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
   (by unfold powN; positivity)) (by unfold powN; positivity))
 have h₂:(t:ℝ)≤3:=by exact_mod_cast ht
 have h₃:(t:ℝ)≤ s:=by exact_mod_cast hs
 unfold powN
 rw [← Real.rpow_mul_natCast (by positivity:(0:ℝ)≤n),
   ← Real.rpow_mul_natCast (by positivity:(0:ℝ)≤n),Nat.cast_sub hs,
   ← Real.rpow_add hnp,← Real.rpow_add hnp]
 exact Real.rpow_le_rpow_of_exponent_le (L78_m37 hn) (by linarith)
lemma L78_m161 (S T:Fam n):
   fair (S\T)=pwr (S∩T).card/pwr S.card:=by
 unfold fair pwr
 rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add,add_comm,
   card_sdiff_add_card_inter]
lemma L78_m162 (m j:ℕ):
   nu m j=(m.choose j:ℝ)/pwr (j.choose 2):=by
 unfold nu d pwr
 rw [Real.rpow_neg zero_le_two,Real.rpow_natCast,div_eq_mul_inv]
lemma L78_m163 (m:ℕ):0≤pwr m:=by unfold pwr; positivity
lemma L78_m164 (hn:cutoff≤n) (h:Dense n b y)
    {j t:ℕ} {T I:Fam n}
   (hr:85*n≤100*R.card) (hj:j≤b) (ht:t≤3)
   (g:Block n→ℕ)
   (hg:∀ s,((R.powersetCard j).filter (fun U=>g U=s)).card≤
     R.card.choose (j-s)*(b*b)^s)
   (hh:∀ U∈T,U∈R.powersetCard j∧t≤g U∧g U≤j∧
     8*(pairs U∩I).card≤(g U-t)*(3*(b-1)+24)+80):
   (∑ U∈T,fair (pairs U\I))≤nu R.card j*powN n (5/1000-(t:ℝ)):=by
 let A (s:ℕ):=(R.powersetCard j).filter (fun U=>g U=s)
 let v (s:ℕ):=if t≤ s then 1024*powN n (8/10)^(s-t)/pwr (j.choose 2) else 0
 have hv (s:ℕ):0≤v s:=by unfold v pwr powN; split <;> positivity
 have hh' (U:Block n) (hu:U∈T):
     ∃ i∈range (j+1),U∈A i∧fair (pairs U\I)≤v i:=by
   obtain ⟨hU,hs,hl,hs'⟩:=hh U hu
   have hc:=(mem_powersetCard.mp hU).2
   refine ⟨_,mem_range.mpr (Nat.lt_succ_of_le hl),mem_filter.mpr ⟨hU,rfl⟩,?_⟩
   unfold v
   rw [if_pos hs,L78_m161,show (pairs U).card=j.choose 2 by rw [pairs,card_powersetCard,hc]]
   exact div_le_div_of_nonneg_right (L78_m159 hn h hs') (by unfold pwr; positivity)
 have hb (s:ℕ) (hs:s∈range (j+1)):
     ((A s).card:ℝ)*v s≤nu R.card j*powN n (4/1000-(t:ℝ)):=by
   have hs₀:s≤j:=Nat.le_of_lt_succ (mem_range.mp hs)
   unfold v
   split
   next hs'=>
     have ha:((A s).card:ℝ)≤(R.card.choose (j-s):ℝ)*((b:ℝ)*b)^s:=by
       exact_mod_cast hg s
     have he:=ha.trans (L78_m116 hn h hr hj hs₀)
     rw [L78_m162,← mul_div_assoc,div_mul_eq_mul_div]
     apply div_le_div_of_nonneg_right _ (by unfold pwr; positivity)
     apply le_trans (mul_le_mul_of_nonneg_right he (by unfold powN; positivity))
     rw [mul_assoc]
     exact mul_le_mul_of_nonneg_left (L78_m160 hn h ht hs') (by positivity)
   rw [mul_zero]
   unfold nu powN
   positivity
 apply le_trans (L78_m156 _ A v (j+1) hv hh' hb)
 rw [Nat.cast_add,Nat.cast_one,mul_left_comm]
 apply mul_le_mul_of_nonneg_left _ (by unfold nu; positivity)
 have h₁:(j:ℝ)+1≤powN n (1/1000):=
   le_trans (add_le_add_left (Nat.cast_le.mpr hj) _) (L78_m113 hn h).2.2.1
 apply le_trans (mul_le_mul_of_nonneg_right h₁ (by unfold powN; positivity))
 rw [L78_m51 hn]
 exact L78_m50 hn (by linarith)
lemma L78_m165 (hn:cutoff≤n) (h:Dense n b y)
    {j t:ℕ} (hp:P∈shapes R K (b-1) r)
   (hr:85*n≤100*V.card) (hj:b-1≤j) (hj':j≤b)
   (ht:t≤2)
   (hh:∀ U∈T,U∈V.powersetCard j∧t≤(pairs U∩inside P).card∧
     ∀ X∈P,4*(U∩X).card≤3*(b-1)):
   (∑ U∈T,fair (pairs U\inside P))≤nu V.card j*powN n (5/1000-(t:ℝ)):=by
 have hc:=L78_m56 hn h
 have hj₀:0<j:=by omega
 apply L78_m164 hn h hr hj' (by omega) (fun U=>∑ X∈P,((U∩X).card-1))
 · intro s
   exact (L78_m151 hp hj hj₀ s).trans
     (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hj' hj') _))
 intro U hu
 obtain ⟨hU,hm,hl⟩:=hh U hu
 let s:=∑ X∈P,((U∩X).card-1)
 have hs:s≤j:=(L78_m149 hp hj₀ hU).1
 by_cases hm':1<(pairs U∩inside P).card
 · obtain ⟨h₁,h₂⟩:=L78_m153 hp hl hm'
   change 2≤ s at h₁
   change 8*(pairs U∩inside P).card≤(s-2)*(3*(b-1)+8)+24 at h₂
   exact ⟨hU,ht.trans h₁,hs,h₂.trans (Nat.add_le_add
     (Nat.mul_le_mul (Nat.sub_le_sub_left ht s) (by omega)) (by omega))⟩
 refine ⟨hU,?_,hs,?_⟩
 · by_cases ht':t=0
   · exact ht' ▸ Nat.zero_le _
   obtain ⟨e,he⟩:=card_pos.mp (show 0<(pairs U∩inside P).card by omega)
   obtain ⟨he,he'⟩:=mem_inter.mp he
   obtain ⟨X,hX,he''⟩:=mem_biUnion.mp he'
   have hi:e∈pairs (U∩X):=by rw [← L78_m158]; exact mem_inter.mpr ⟨he,he''⟩
   obtain ⟨hi,he⟩:=mem_powersetCard.mp hi
   have hh:=card_le_card hi
   apply le_trans _ (single_le_sum (f:=fun X=>(U∩X).card-1)
     (fun _ _=>Nat.zero_le _) hX)
   omega
 · omega
lemma L78_m166 {c:ℕ}
   (hu:U∈clean c H R):
   pairs U\((inside P\inside H)∪inside H)=pairs U\inside P:=by
 have hd:=(mem_filter.mp hu).2
 ext e
 simp only [Finset.mem_sdiff,mem_union]
 by_cases he:e∈pairs U
 · simp [disjoint_left.mp hd he]
 · simp [he]
lemma L78_m167 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M):
   let c:=b-1
   let W:=inside P\inside H
   let F (U:Block n):=pairs U\(W∪inside H)
   (∀ U∈T,U∈clean c H R∧1<(pairs U∩W).card∧
     ∀ V∈P,4*(U∩V).card≤3*c)→
   (∑ U∈T,fair (F U))≤nu M c*powN n (-14/10):=by
 intro c W F ht
 have he (U:Block n) (hu:U∈T):fair (F U)=fair (pairs U\inside P):=
   congrArg fair (L78_m166 (ht U hu).1)
 rw [sum_congr rfl he,← hr]
 apply le_trans _ (mul_le_mul_of_nonneg_left
   (L78_m50 hn (by norm_num:5/1000-((2:ℕ):ℝ)≤-14/10)) (by unfold nu; positivity))
 apply L78_m165 hn h hp (hr.symm ▸ u.params.1) le_rfl (Nat.sub_le _ _) le_rfl
 intro U hu
 obtain ⟨hj,hm,hl⟩:=ht U hu
 refine ⟨(mem_filter.mp hj).1,Nat.le_trans (Nat.succ_le_of_lt hm) (card_le_card ?_),hl⟩
 intro e he
 obtain ⟨he,hw⟩:=mem_inter.mp he
 exact mem_inter.mpr ⟨he,(Finset.mem_sdiff.mp hw).1⟩
lemma L78_m168 {j l:ℕ}
   (hb:1≤b) (hx:X.card≤b) (hj:b-1≤j) (hj':j≤b) (hl:l≤j):
   ((R.powersetCard j).filter (fun U=>(U\X).card=l)).card≤
     b^(l+1)*n^l:=by
 let D:=(X.powersetCard (j-l)) ×ˢ (R.powersetCard l)
 have hs:((R.powersetCard j).filter (fun U=>(U\X).card=l))⊆
     D.image (fun p=>p.1∪p.2):=by
   intro U hu
   obtain ⟨hr,he⟩:=mem_filter.mp hu
   obtain ⟨hh,hc⟩:=mem_powersetCard.mp hr
   have hi:=card_sdiff_add_card_inter U X
   refine mem_image.mpr ⟨(U∩X,U\X),mem_product.mpr
     ⟨mem_powersetCard.mpr ⟨inter_subset_right,by change (U∩X).card=j-l; omega⟩,
      mem_powersetCard.mpr ⟨fun _ h=>hh (Finset.mem_sdiff.mp h).1,he⟩⟩,?_⟩
   change U∩X∪U\X=U
   ext v
   simp only [Finset.mem_sdiff,mem_inter,mem_union]
   by_cases h:v∈X <;> simp [h]
 apply le_trans ((card_le_card hs).trans card_image_le)
 rw [card_product,card_powersetCard,card_powersetCard]
 have hr:R.card≤n:=by simpa using card_le_univ R
 apply Nat.mul_le_mul _ ((Nat.choose_le_choose _ hr).trans (Nat.choose_le_pow _ _))
 apply le_trans (Nat.choose_le_choose _ hx)
 rw [← Nat.choose_symm (show j-l≤b by omega)]
 apply le_trans (Nat.choose_le_pow _ _)
 exact Nat.pow_le_pow_right (by omega) (by omega)
lemma L78_m169 (hn:cutoff≤n) (h:Dense n b y) {j l t:ℕ}
   (hj:b-1≤j) (hl:3*(b-1)<4*(j-l)) (ht:t≤2) (ht':t≤l):
   (b:ℝ)^(l+1)*n^l*(1/pwr ((j-l-2)*l))≤powN n (1/1000-994/1000*t):=by
 have hp:=L78_m38 hn
 have hnp:=L78_m37 hn
 have h₁:=(L78_m113 hn h).1
 have h₂:powN n (1001/1000*(l:ℝ)+994/1000*t)≤pwr ((j-l-2)*l):=by
   unfold pwr
   rw [pow_mul]
   have hh:(t:ℝ)≤l:=by exact_mod_cast ht'
   by_cases h₀:l≤5
   · have he:powN n (1998/1000)≤pwr (j-l-2):=by
       have ha:=(L78_m42 hn h).2.2
       have hb:pwr (b-1)≤pwr (j-l-2)*128:=by
         unfold pwr
         rw [show (128:ℝ)=2^7 by norm_num,← pow_add]
         exact pow_le_pow_right₀ (by norm_num) (by omega)
       apply le_of_mul_le_mul_right _ (by norm_num:(0:ℝ)<128)
       apply le_trans _ (ha.trans hb)
       have hc:(128:ℝ)≤powN n (1/1000):=le_trans (by norm_num) (L78_m113 hn h).2.2.2.2
       apply le_trans (mul_le_mul_of_nonneg_left hc (L78_m47 _ _))
       rw [L78_m51 hn]
       exact L78_m50 hn (by norm_num)
     apply le_trans _ (pow_le_pow_left₀ (L78_m47 _ _) he l)
     unfold powN
     rw [← Real.rpow_mul_natCast hp.le]
     exact Real.rpow_le_rpow_of_exponent_le hnp (by linarith [Nat.cast_nonneg (α:=ℝ) l])
   have he:powN n (1399/1000)≤pwr (j-l-2):=by
     have ha:=L78_m157 hn h hl
     have hb:pwr (j-l)≤pwr (j-l-2)*4:=by
       unfold pwr
       rw [show (4:ℝ)=2^2 by norm_num,← pow_add]
       exact pow_le_pow_right₀ (by norm_num) (by omega)
     apply le_of_mul_le_mul_right _ (by norm_num:(0:ℝ)<4)
     apply le_trans _ (ha.trans hb)
     have hc:(4:ℝ)≤powN n (1/1000):=le_trans (by norm_num) (L78_m113 hn h).2.2.2.2
     apply le_trans (mul_le_mul_of_nonneg_left hc (L78_m47 _ _))
     rw [L78_m51 hn]
     exact L78_m50 hn (by norm_num)
   apply le_trans _ (pow_le_pow_left₀ (L78_m47 _ _) he l)
   have ht₁:(t:ℝ)≤2:=by exact_mod_cast ht
   have ht₂:(6:ℝ)≤l:=by exact_mod_cast (show 6≤l by omega)
   unfold powN
   rw [← Real.rpow_mul_natCast hp.le]
   exact Real.rpow_le_rpow_of_exponent_le hnp (by linarith)
 rw [← mul_div_assoc,mul_one,div_le_iff₀ (by unfold pwr; positivity)]
 apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (L78_m47 _ _))
 apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg b) h₁ _) (by positivity))
 rw [L78_m51 hn]
 unfold powN
 rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast (n:ℝ) l,← Real.rpow_add hp]
 push_cast
 exact Real.rpow_le_rpow_of_exponent_le hnp (by linarith)
lemma L78_m170 (hn:cutoff≤n) (h:Dense n b y)
    {j t:ℕ}
   (hj:b-1≤j) (hj':j≤b) (ht:t≤2)
   (hx:X.card≤b) (f:Block n→ℝ)
   (hf:∀ U∈T,f U≤1/pwr (((U∩X).card-2)*(U\X).card))
   (hh:∀ U∈T,U∈R.powersetCard j∧t≤(U\X).card∧
     3*(b-1)<4*(U∩X).card):
   (∑ U∈T,f U)≤
     powN n (2/1000-994/1000*t):=by
 let A (l:ℕ):=(R.powersetCard j).filter (fun U=>(U\X).card=l)
 let v (l:ℕ):=if t≤l∧3*(b-1)<4*(j-l) then 1/pwr ((j-l-2)*l) else 0
 have hv (l:ℕ):0≤v l:=by unfold v pwr; split <;> positivity
 have hh' (U:Block n) (hu:U∈T):
     ∃ i∈range (j+1),U∈A i∧f U≤v i:=by
   obtain ⟨hU,hs,h₁⟩:=hh U hu
   have hc:=(mem_powersetCard.mp hU).2
   have hi:=card_sdiff_add_card_inter U X
   have he:j-(U\X).card=(U∩X).card:=by omega
   refine ⟨(U\X).card,mem_range.mpr (by omega),mem_filter.mpr ⟨hU,rfl⟩,?_⟩
   unfold v
   rw [if_pos (show t≤(U\X).card∧3*(b-1)<4*(j-(U\X).card) from ⟨hs,by omega⟩),he]
   exact hf U hu
 have hb (l:ℕ) (hl:l∈range (j+1)):
     ((A l).card:ℝ)*v l≤powN n (1/1000-994/1000*t):=by
   have hl₀:l≤j:=Nat.le_of_lt_succ (mem_range.mp hl)
   unfold v
   split
   next hs'=>
     have ha:((A l).card:ℝ)≤(b:ℝ)^(l+1)*n^l:=by
       exact_mod_cast L78_m168 (R:=R) (L78_m42 hn h).1 hx hj hj' hl₀
     exact (mul_le_mul_of_nonneg_right ha (by unfold pwr; positivity)).trans
       (L78_m169 hn h hj hs'.2 ht hs'.1)
   rw [mul_zero]
   unfold powN
   positivity
 apply le_trans (L78_m156 _ A v (j+1) hv hh' hb)
 rw [Nat.cast_add,Nat.cast_one]
 have h₁:(j:ℝ)+1≤powN n (1/1000):=
   le_trans (add_le_add_left (Nat.cast_le.mpr hj') _) (L78_m113 hn h).2.2.1
 apply le_trans (mul_le_mul_of_nonneg_right h₁ (by unfold powN; positivity))
 rw [L78_m51 hn]
 exact L78_m50 hn (by linarith)
lemma L78_m171 {α:Type} {S T:Finset α} {f g:α→ℝ}
   (h₀:∀ i∈T,0≤g i) (h:∀ i∈S,f i≠0→i∈T∧f i≤g i):
   (∑ i∈S,f i)≤∑ i∈T,g i:=by
 rw [← sum_filter_of_ne (p:=fun i=>f i≠0) (fun _ _ h=>h)]
 apply le_trans _ (sum_le_sum_of_subset_of_nonneg
   (show S.filter (fun i=>f i≠0)⊆T by
     intro i hi
     obtain ⟨hi,hf⟩:=mem_filter.mp hi
     exact (h i hi hf).1) (fun i hi _=>h₀ i hi))
 exact sum_le_sum fun i hi=>
   (h i (mem_filter.mp hi).1 (mem_filter.mp hi).2).2
lemma L78_m172 (hn:cutoff≤n) {x y z:ℝ} {A B:ℝ}
   (ha:A≤powN n x) (hb:B≤powN n y)
   (h:x+y≤z) (hb':0≤B):
   A*B≤powN n z:=by
 apply le_trans (mul_le_mul ha hb hb' (L78_m47 _ _))
 rw [L78_m51 hn]
 exact L78_m50 hn h
lemma L78_m173 (hh:¬ X⊆Y):1≤(X\Y).card:=by
 obtain ⟨x,hx,hy⟩:=not_subset.mp hh
 exact card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hy⟩⟩
lemma L78_m174 (hn:cutoff≤n) (h:Dense n b y)
     {j:ℕ}
   (hp:P∈shapes R K (b-1) r) (hj:b-1≤j) (hj':j≤b)
   (ht:∀ U∈T,U∈V.powersetCard j∧(∀ X∈P,¬ U⊆X)∧
     ¬ ∀ X∈P,4*(U∩X).card≤3*(b-1)):
   (∑ U∈T,fair (pairs U\inside P))≤powN n (8/1000):=by
 have hh:=L78_m17 hp
 have hs (X:Block n) (hX:X∈P):=(hh.1.2.2.2 X hX).2
 let p (U X:Block n):=4*(U∩X).card≤3*(b-1)
 let f (U:Block n):=fair (pairs U\inside P)
 calc
   _≤∑ U∈T,∑ X∈P,if ¬ p U X then f U else 0:=by
     apply L78_m171
     · exact fun _ _=>sum_nonneg fun _ _=>by unfold f fair pwr; split <;> positivity
     intro U hu _
     have hi:¬ ∀ X∈P,p U X:=(ht U hu).2.2
     push Not at hi
     obtain ⟨X,hX,hp⟩:=hi
     refine ⟨hu,?_⟩
     apply le_trans _ (single_le_sum (f:=fun X=>if ¬p U X then f U else 0)
       (fun _ _=>by unfold f fair pwr; split <;> positivity) hX)
     rw [if_pos hp]
   _≤∑ _X∈P,powN n (-992/1000):=by
     rw [sum_comm]
     apply sum_le_sum
     intro X hX
     rw [← sum_filter]
     have hx:=hs X hX
     apply le_trans _ (show powN n (2/1000-994/1000*((1:ℕ):ℝ))≤powN n (-992/1000)
       from L78_m50 hn (by norm_num))
     apply L78_m170 (R:=V) (X:=X) hn h hj hj'
       (by omega) (hx.trans (Nat.sub_le b 1)) f
     · intro U _
       have hd:Disjoint (pairs U) (inside (∅:Fam n)):=by simp [inside]
       have hi:=L78_m154 hp hX hd
       simp [inside] at hi
       apply one_div_le_one_div_of_le (by unfold pwr; positivity)
       exact pow_le_pow_right₀ (by norm_num) (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hi)
     intro U hu
     obtain ⟨hu,hi⟩:=mem_filter.mp hu
     exact ⟨(ht U hu).1,L78_m173 ((ht U hu).2.1 X hX),lt_of_not_ge hi⟩
   _≤_:=by
     rw [sum_const,nsmul_eq_mul,hh.1.2.2.1]
     have hK:(K:ℝ)≤powN n 1:=by rw [powN,Real.rpow_one]; exact_mod_cast L78_m155 hp
     exact L78_m172 hn hK le_rfl (by norm_num) (L78_m47 _ _)
lemma L78_m175 (hn:cutoff≤n) (h:Dense n b y)
     (hp:P∈shapes R K (b-1) r) (H:Fam n):
   let c:=b-1
   let W:=inside P\inside H
   let F (U:Block n):=pairs U\(W∪inside H)
   (∀ U∈T,U∈clean c H R∧¬ pairs U⊆W∪inside H∧
     ∃ V∈P,3*c<4*(U∩V).card)→
   (∑ U∈T,fair (F U))≤powN n (7/10):=by
 intro c W F ht
 have he (U:Block n) (hu:U∈T):fair (F U)=fair (pairs U\inside P):=
   congrArg fair (L78_m166 (ht U hu).1)
 rw [sum_congr rfl he]
 apply le_trans _ (L78_m50 hn (by norm_num:(8:ℝ)/1000≤7/10))
 apply L78_m174 (V:=R) hn h hp le_rfl (Nat.sub_le b 1)
 intro U hu
 obtain ⟨hj,hm,V,hV,hv⟩:=ht U hu
 refine ⟨(mem_filter.mp hj).1,?_,fun hh=>(not_le_of_gt hv) (hh V hV)⟩
 intro X hX hs
 apply hm
 intro e he
 obtain ⟨hs',hs''⟩:=mem_powersetCard.mp he
 exact mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨mem_biUnion.mpr
   ⟨X,hX,mem_powersetCard.mpr ⟨fun _ h=>hs (hs' h),hs''⟩⟩,
   disjoint_left.mp (mem_filter.mp hj).2 he⟩))
lemma L78_m176 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧1<(pairs U∩W).card)
   let F (U:Block n):=pairs U\(W∪inside H)
   (∑ U∈T,fair (F U))≤nu M c*powN n (-14/10)+powN n (7/10):=by
 intro c W J T F
 let small (U:Block n):=∀ V∈P,4*(U∩V).card≤3*c
 rw [← sum_filter_add_sum_filter_not T small]
 apply add_le_add
 · apply L78_m167 hn h u hp hr
   intro U hU
   obtain ⟨hu,hs⟩:=mem_filter.mp hU
   obtain ⟨hj,_,hm⟩:=mem_filter.mp hu
   exact ⟨hj,hm,hs⟩
 · apply L78_m175 hn h hp H
   intro U hU
   obtain ⟨hu,hs⟩:=mem_filter.mp hU
   obtain ⟨hj,hf,_⟩:=mem_filter.mp hu
   refine ⟨hj,hf,?_⟩
   by_contra he
   exact hs (fun V hV=>le_of_not_gt (fun h'=>he ⟨V,hV,h'⟩))
lemma L78_m177 (p:Block n→ℝ) (U V:Fam n):
   allOn p U*allOn p (V\U)=allOn p (U∪V):=by
 have he:U∪V=U∪(V\U):=by
   ext e
   simp only [mem_union,Finset.mem_sdiff]
   by_cases h:e∈U <;> simp [h]
 have hd:Disjoint U (V\U):=disjoint_left.mpr
   fun _ h h'=>(Finset.mem_sdiff.mp h').2 h
 rw [he,allOn,allOn,allOn,prod_union hd]
lemma L78_m178 {p:Block n→ℝ} (hp:∀ e,0≤p e∧p e<1)
   {U V:Fam n} (hs:U⊆V):
   allOn p V≤allOn p U:=by
 have h₁:0≤allOn p U:=prod_nonneg fun _ _=>(hp _).1
 have h₂:allOn p (V\U)≤1:=
   prod_le_one (fun _ _=>(hp _).1) (fun _ _=>(hp _).2.le)
 have he:allOn p (V\U)*allOn p U=allOn p V:=prod_sdiff hs
 rw [← he]
 exact mul_le_of_le_one_left h₁ h₂
lemma L78_m179 {p:Block n→ℝ} (hp:∀ e,0≤p e∧p e<1)
   {k:ℕ} (E:Fin k→Fam n) (U:Fam n)
   (D:Finset (Fin k)) {δ:ℝ} (hδ:0≤δ)
   (hd:∀ d∈D,¬ Disjoint (E d) U)
   (hl:∀ d∈D,(allOn p (E d\U))^2≤δ):
   let v (d:Fin k):=allOn p (E d\U)
   let r:=∑ d∈D,v d
   let err':=∑ d∈D,v d *
     (∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p (E e\(U∪E d)))
   r^2≤2*err'+δ:=by
 intro v r err'
 let N (d:Fin k):=univ.filter fun e=>e≠d∧¬ Disjoint (E e) (U∪E d)
 let w (d:Fin k):=∑ e∈N d,allOn p (E e\(U∪E d))
 have hv (i:Fin k):0≤v i:=prod_nonneg fun _ _=>(hp _).1
 have hx (d:Fin k) (hd':d∈D):r≤v d+w d:=by
   have hs:D.erase d⊆N d:=by
     intro e he
     obtain ⟨hne,he'⟩:=mem_erase.mp he
     refine mem_filter.mpr ⟨mem_univ _,hne,?_⟩
     obtain ⟨b,hb,hb'⟩:=not_disjoint_iff.mp (hd e he')
     exact not_disjoint_iff.mpr ⟨b,hb,mem_union.mpr (.inl hb')⟩
   unfold r
   rw [← add_sum_erase D v hd']
   apply add_le_add le_rfl
   calc
     _≤∑ e∈D.erase d,allOn p (E e\(U∪E d)):=by
       apply sum_le_sum
       intro e _
       apply L78_m178 hp
       intro b hb
       obtain ⟨h₁,h₂⟩:=Finset.mem_sdiff.mp hb
       exact Finset.mem_sdiff.mpr ⟨h₁,fun h=>h₂ (mem_union.mpr (.inl h))⟩
     _≤_:=sum_le_sum_of_subset_of_nonneg hs
       (fun _ _ _=>prod_nonneg fun _ _=>(hp _).1)
 have hs:r^2≤r*Real.sqrt δ+err':=by
   calc
     _=∑ d∈D,v d*r:=by rw [← sum_mul,pow_two]
     _≤∑ d∈D,(v d*Real.sqrt δ+v d*w d):=by
       apply sum_le_sum
       intro d hd'
       rw [← mul_add]
       apply mul_le_mul_of_nonneg_left _ (hv d)
       apply (hx d hd').trans
       have he:v d≤Real.sqrt δ:=by
         have hh:(v d)^2≤δ:=hl d hd'
         nlinarith only [hh,Real.sqrt_nonneg δ,Real.sq_sqrt hδ]
       exact add_le_add he le_rfl
     _=_:=by rw [sum_add_distrib,← sum_mul]
 nlinarith only [hs,Real.sq_sqrt hδ,sq_nonneg (r - Real.sqrt δ)]
lemma L78_m180 (p:Block n→ℝ) {k:ℕ} (E:Fin k→Fam n)
   (U:Fam n) (D B:Finset (Fin k)):
   let v (d:Fin k):=allOn p (E d\U)
   let s:=∑ d∈B,v d
   let err':=∑ d∈D,v d *
     (∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p (E e\(U∪E d)))
   allOn p U*s=(∑ d∈B,allOn p (U∪E d))∧
   allOn p U*err'=(∑ d∈D,
     ∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p ((U∪E d)∪E e)):=by
 intro v s err'
 constructor
 · unfold s v
   rw [mul_sum]
   exact sum_congr rfl fun d _=>L78_m177 p U (E d)
 unfold err' v
 rw [mul_sum]
 apply sum_congr rfl
 intro d _
 rw [← mul_assoc,L78_m177,mul_sum]
 exact sum_congr rfl fun e _=>L78_m177 p (U∪E d) (E e)
lemma L78_m181 (p:Block n→ℝ) (hp:∀ e,0≤p e∧p e<1)
   (hu:∀ e,p e≤2/3) (U:Fam n):
   (allOn p U)^2≤fair U:=by
 unfold allOn fair pwr
 rw [pow_two,← prod_mul_distrib]
 calc
   _≤∏ _e∈U,(1:ℝ)/2:=by
     apply Finset.prod_le_prod
     · intro e _
       exact mul_nonneg (hp e).1 (hp e).1
     intro e _
     nlinarith only [hu e,(hp e).1]
   _=_:=by rw [prod_const,div_pow,one_pow]
lemma L78_m182 (hn:cutoff≤n) (h:Dense n b y):
   let c:=b-1
   c≤c.choose 2∧4/pwr c≤powN n (-18/10):=by
 intro c
 have hc:2<c:=L78_m56 hn h
 have he:=Nat.choose_succ_right_eq c 1
 rw [Nat.choose_one_right] at he
 constructor
 · nlinarith only [he,Nat.mul_le_mul_left c (show 2≤c-1 by omega)]
 have h₁:4≤powN n (1/1000):=le_trans (by norm_num) (L78_m113 hn h).2.2.2.2
 rw [div_le_iff₀ (by unfold pwr; positivity)]
 apply le_trans _ (mul_le_mul_of_nonneg_left (L78_m42 hn h).2.2 (L78_m47 _ _))
 rw [L78_m51 hn]
 exact h₁.trans (L78_m50 hn (by norm_num))
lemma L78_m183 (H:Fam n) (R:Block n) (c:ℕ) {x a:ℝ}
   (hx:|x|≤1/2) (ha:0≤a) (ha':a≤1/2):
   let J:=clean c H R
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   (∀ e,0≤q e∧q e<1)∧(∀ e,q e≤2/3):=by
 intro J p q
 refine ⟨L78_m93 p (fun _=>L78_m94 _) _ _ ha,?_⟩
 intro e
 unfold q
 split
 · linarith [Real.add_one_le_exp (-a)]
 split
 · let v:=if e∈free H R then x else 0
   have hv:v≤1/2:=by unfold v; split; exact (abs_le.mp hx).2; norm_num
   have he:exp v≤2:=by
     apply le_trans (Real.exp_le_exp.mpr hv)
     exact (Real.exp_bound_div_one_sub_of_interval (by norm_num:(0:ℝ)≤1/2)
       (by norm_num)).trans (by norm_num)
   change exp v/(1+exp v)≤2/3
   rw [div_le_iff₀ (by positivity)]
   linarith
 norm_num
lemma L78_m184 {V U:Fam n} {c:ℕ} (hc:2<c)
   (hz:Z.card=c) (hu:U⊆insert Z (pairs Z))
   (hv:(pairs Y\V).card≤1)
   (hy:Y.card=c+1∨(Y.card=c∧(Y∩Z).card=2)):
   c≤(V\U).card+2:=by
 have hs:pairs Y∩U⊆pairs (Y∩Z):=by
   intro e he
   obtain ⟨he₁,he₂⟩:=mem_inter.mp he
   obtain ⟨hey,hec⟩:=mem_powersetCard.mp he₁
   have hez:e∈pairs Z:=by
     rcases mem_insert.mp (hu he₂) with rfl|hh
     · omega
     exact hh
   refine mem_powersetCard.mpr ⟨?_,hec⟩
   exact fun _ hw=>mem_inter.mpr ⟨hey hw,(mem_powersetCard.mp hez).1 hw⟩
 have h₁:=card_le_card hs
 rw [show (pairs (Y∩Z)).card=(Y∩Z).card.choose 2 from card_powersetCard _ _] at h₁
 have hs':pairs Y\U⊆(V\U)∪(pairs Y\V):=by
   intro e he
   obtain ⟨he',hu'⟩:=Finset.mem_sdiff.mp he
   by_cases h:e∈V
   · exact mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨h,hu'⟩))
   exact mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨he',h⟩))
 have h₂:=(card_le_card hs').trans (card_union_le _ _)
 have h₃:=card_sdiff_add_card_inter (pairs Y) U
 have h₄:(pairs Y).card=Y.card.choose 2:=card_powersetCard _ _
 rcases hy with hy|⟨hy,hy'⟩
 · have h₅:(Y∩Z).card.choose 2≤c.choose 2:=
     Nat.choose_le_choose _ ((card_le_card inter_subset_right).trans hz.le)
   rw [hy,Nat.choose_succ_succ,Nat.choose_one_right] at h₄
   change (pairs Y).card=c+c.choose 2 at h₄
   omega
 rw [hy'] at h₁
 have hh:(2:ℕ).choose 2=1:=Nat.choose_self _
 have he:=Nat.choose_succ_right_eq c 1
 rw [Nat.choose_one_right] at he
 have h₅:c≤c.choose 2:=by
   nlinarith only [he,Nat.mul_le_mul_left c (show 2≤c-1 by omega)]
 rw [hy] at h₄
 omega
lemma L78_m185 (hn:cutoff≤n) (h:Dense n b y) {p:Block n→ℝ}
   (hp:∀ e,0≤p e∧p e<1) (hu:∀ e,p e≤2/3)
    (hs:b-1≤S.card+2):
   (allOn p S)^2≤powN n (-18/10):=by
 apply (L78_m181 p hp hu S).trans
 apply le_trans _ (L78_m182 hn h).2
 unfold fair pwr
 rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have he:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hs
 rw [pow_add] at he
 linarith only [he]
lemma L78_m186 {c:ℕ}:
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F:=pairs Y\(W∪inside H)
   Y∈T→Y.card=c∧(pairs Y\insert Y F).card≤1:=by
 intro J T F hy
 simp only [T,J,clean,mem_filter,mem_powersetCard] at hy
 obtain ⟨⟨⟨_,hc⟩,hd⟩,_,hm⟩:=hy
 refine ⟨hc,?_⟩
 apply le_trans _ hm
 apply card_le_card
 intro e he
 obtain ⟨he',hn⟩:=Finset.mem_sdiff.mp he
 refine mem_inter.mpr ⟨he',?_⟩
 by_contra h
 apply hn
 exact mem_insert.mpr (.inr (Finset.mem_sdiff.mpr ⟨he',fun hh=>
   (mem_union.mp hh).elim h (disjoint_left.mp hd he')⟩))
lemma L78_m187
   (hy:Y∈ordinary b H) (hd:Disjoint (pairs Y) W):
   let F:=pairs Y\(W∪inside H)
   Y.card=b∧(pairs Y\F).card≤1:=by
 intro F
 obtain ⟨ht,he⟩:=Finset.mem_sdiff.mp hy
 have hc:=(mem_powersetCard.mp (Finset.mem_sdiff.mp ht).1).2
 have hh:(pairs Y∩inside H).card≤1:=by
   by_contra h
   apply he
   simp only [exceptional,mem_filter]
   exact ⟨ht,by omega⟩
 refine ⟨hc,?_⟩
 apply le_trans _ hh
 apply card_le_card
 intro e he'
 obtain ⟨he₁,he₂⟩:=Finset.mem_sdiff.mp he'
 refine mem_inter.mpr ⟨he₁,?_⟩
 by_contra h
 exact he₂ (Finset.mem_sdiff.mpr ⟨he₁,fun hz=>
   (mem_union.mp hz).elim (disjoint_left.mp hd he₁) h⟩)
lemma L78_m188 (hn:cutoff≤n) (h:Dense n b y) (H W:Fam n)
   (R:Block n) (p:Block n→ℝ) (hp:∀ e,0≤p e∧p e<1)
   (hu:∀ e,p e≤2/3) (L₀:ℕ) (g:ℕ→Block n):
   let c:=b-1
   let F (U:Block n):=pairs U\(W∪inside H)
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let m:=T.card
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   (∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+m∧g j=U)→
   ∀ j< m,∀ i:Fin (L₀+j),
     let Z:=g (L₀+j)
     let Y:=g i.val
     (if i.val<L₀ then Y∈ordinary b H∧Disjoint (pairs Y) W∧
         ((Y∩Z).card=2∨Z⊆Y)
       else (Y∩Z).card=2)→
     (allOn p (E i.val\E (L₀+j)))^2≤powN n (-18/10):=by
 intro c F J T m E hg j hj i Z Y hsel
 have hc:2<c:=L78_m56 hn h
 have hz:Z∈T:=(hg Z).mpr ⟨L₀+j,by omega,by omega,rfl⟩
 have hz':Z.card=c:=(L78_m186 (W:=W) (H:=H) (R:=R) hz).1
 have hs:E (L₀+j)⊆insert Z (pairs Z):=by
   unfold E
   rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ j))]
   intro e he
   rcases mem_insert.mp he with he'|he'
   · exact mem_insert.mpr (.inl he')
   exact mem_insert.mpr (.inr (Finset.mem_sdiff.mp he').1)
 apply L78_m185 hn h hp hu
 by_cases hl:i.val<L₀
 · rw [if_pos hl] at hsel
   obtain ⟨hy,hv⟩:=L78_m187 hsel.1 hsel.2.1
   have he:E i.val=F Y:=if_pos hl
   rw [he]
   exact L78_m184 (Y:=Y) hc hz' hs hv (.inl (by omega))
 rw [if_neg hl] at hsel
 have hy:Y∈T:=(hg Y).mpr ⟨i.val,by omega,by omega,rfl⟩
 obtain ⟨hc',hv⟩:=L78_m186 (W:=W) (H:=H) (R:=R) hy
 have he:E i.val=insert Y (F Y):=if_neg hl
 rw [he]
 exact L78_m184 (Y:=Y) hc hz' hs hv (.inr ⟨hc',hsel⟩)
lemma L78_m189 {c:ℕ}
   (hj:U∈clean c H R) (hm:(pairs U∩W).card≤1):
   fair (pairs U\(W∪inside H))≤2/pwr (c.choose 2):=by
 obtain ⟨hu,hd⟩:=mem_filter.mp hj
 have hc:=(mem_powersetCard.mp hu).2
 have he:pairs U∩(W∪inside H)=pairs U∩W:=by
   rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hd,
     union_empty]
 rw [L78_m161,he,show (pairs U).card=c.choose 2 by rw [pairs,card_powersetCard,hc]]
 apply div_le_div_of_nonneg_right _ (L78_m163 _)
 exact (pow_le_pow_right₀ one_le_two hm).trans (by norm_num)
lemma L78_m190 {m M c:ℕ} {a:ℝ} (ha:0≤a) (hm:m≤M.choose c)
   {z:ℕ→ℝ} (hh:∀ j< m,z j≤a/pwr (c.choose 2)):
   (∑ j∈range m,z j)≤a*nu M c:=by
 apply le_trans (sum_le_sum fun j hj=>hh j (mem_range.mp hj))
 rw [sum_const,nsmul_eq_mul,card_range,L78_m162,← mul_div_assoc,
   ← mul_div_assoc,mul_comm (m:ℝ)]
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
   (Nat.cast_le.mpr hm) ha) (by unfold pwr; positivity)
lemma L78_m191 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
   {x a:ℝ} (hx:|x|≤L n^6/n) (ha:0≤a) (ha':a≤1/2)
   (hav:a*nu M (b-1)≤2*n) (L₀:ℕ) (g:ℕ→Block n):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F (U:Block n):=pairs U\(W∪inside H)
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let q (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   let m:=T.card
   let z (j:ℕ):=allOn q (E (L₀+j))
   (∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+m∧g j=U)→
   (∀ j< m,z j≤powN n (-18/10))∧
     (∑ j∈range m,z j)≤8*n:=by
 intro c W J T F p q E m z hg
 let D:=pwr (c.choose 2)
 have hd:0<D:=by unfold D pwr; positivity
 have hh (j:ℕ) (hj:j< m):z j≤4*a/D:=by
   have hu:g (L₀+j)∈T:=(hg _).mpr ⟨L₀+j,Nat.le_add_right _ _,Nat.add_lt_add_left hj _,rfl⟩
   unfold z E
   rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ j))]
   obtain ⟨hx',hx'',_⟩:=L78_m141 hn h u hp hx
   have ht:=(L78_m107 hn).2.2.2.1
   obtain ⟨hj,_,hm⟩:=mem_filter.mp hu
   apply le_trans (L78_m146 (W:=W) (L78_m56 hn h) ha (hx'.trans ht) (hx''.trans ht) hj)
   apply le_trans (mul_le_mul_of_nonneg_left (L78_m189 hj hm) (by positivity:0≤2*a))
   rw [← mul_div_assoc]
   exact le_of_eq (congrArg (fun u=>u/pwr (c.choose 2)) (by ring))
 constructor
 · intro j hj
   apply (hh j hj).trans
   apply le_trans _ (L78_m182 hn h).2
   have hc:pwr c≤D:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (L78_m182 hn h).1
   apply le_trans (div_le_div_of_nonneg_right (show 4*a≤4 by linarith) hd.le)
   exact div_le_div_of_nonneg_left (by norm_num) (by unfold pwr; positivity) hc
 have hm:m≤M.choose c:=by
   have ht:T⊆J:=filter_subset _ _
   have hj:J⊆R.powersetCard c:=filter_subset _ _
   have hc:=(card_le_card ht).trans (card_le_card hj)
   rwa [card_powersetCard,hr] at hc
 apply le_trans (L78_m190 (by positivity:0≤4*a) hm hh)
 change a*nu M c≤_ at hav
 linarith only [hav]
lemma L78_m192 (hn:cutoff≤n):
   12*powN n (-18/10)*(8*n)+30*powN n (-5/100)≤eps n/100:=by
 have h₁:(n:ℝ)*powN n (-18/10)≤powN n (-5/100):=by
   rw [L78_m114 n,L78_m51 hn]
   exact L78_m50 hn (by norm_num)
 have h₂:126≤powN n (1/1000):=L78_m65 hn (by norm_num)
 apply le_trans (show 12*powN n (-18/10)*(8*n)+30*powN n (-5/100)≤
     126*powN n (-5/100) by linarith only [h₁])
 apply le_trans (mul_le_mul_of_nonneg_right h₂ (L78_m47 _ _))
 rw [L78_m51 hn]
 exact (L78_m50 hn (by norm_num)).trans (L78_m53 hn)
lemma L78_m193 {p:Block n→ℝ} (hp:∀ e,0≤p e∧p e<1)
   {k:ℕ} (E:Fin k→Fam n) (U:Fam n)
   (D B:Finset (Fin k)) {δ:ℝ} (hδ:0≤δ)
   (hd:∀ d∈D,¬ Disjoint (E d) U)
   (hl:∀ d∈D,(allOn p (E d\U))^2≤δ) (hu:allOn p U≤δ):
   let P:=allOn p U
   let v (d:Fin k):=allOn p (E d\U)
   let s:=∑ d∈B,v d
   let r:=∑ d∈D,v d
   let err':=∑ d∈D,v d *
     (∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p (E e\(U∪E d)))
   let pairs':=∑ d∈B,allOn p (U∪E d)
   let triples:=∑ d∈D,
     ∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p ((U∪E d)∪E e)
   2*P^2+10*P*(s+r^2+err')≤12*δ*P+30*(pairs'+triples):=by
 intro P v s r err' pairs' triples
 have hP:0≤P:=prod_nonneg fun _ _=>(hp _).1
 have hs:0≤ s:=sum_nonneg fun _ _=>prod_nonneg fun _ _=>(hp _).1
 have hr:r^2≤2*err'+δ:=L78_m179 hp E U D hδ hd hl
 have hh:P*s=pairs'∧P*err'=triples:=L78_m180 p E U D B
 rw [← hh.1,← hh.2]
 change P≤δ at hu
 linarith only [mul_le_mul_of_nonneg_left hu hP,mul_le_mul_of_nonneg_left hr hP,
   mul_nonneg hP hs]
lemma L78_m194 (hn:cutoff≤n) {m:ℕ} {f P S:ℕ→ℝ}
   (hf:∀ j< m,f j≤12*powN n (-18/10)*P j+30*S j)
   (hp:(∑ j∈range m,P j)≤8*n)
   (hs:(∑ j∈range m,S j)≤powN n (-5/100)):
   (∑ j∈range m,f j)≤eps n/100:=by
 apply le_trans _ (L78_m192 hn)
 calc
   _≤∑ j∈range m,(12*powN n (-18/10)*P j+30*S j):=
     sum_le_sum fun j hj=>hf j (mem_range.mp hj)
   _≤_:=by
     rw [sum_add_distrib,← mul_sum,← mul_sum]
     exact add_le_add (mul_le_mul_of_nonneg_left hp (by unfold powN; positivity))
       (mul_le_mul_of_nonneg_left hs (by norm_num))
lemma L78_m195 {x y a b e t:ℝ} (ha:0≤a) (hb:0≤b)
   (he:0≤e) (ht':t≤1)
   (hx:|x-a|≤e*a) (hy:|y-b|≤t*b):
   |x*y-a*b|≤(2*e+t)*(a*b):=by
 have hh:|y|≤2*b:=by
   have h':=abs_add_le (y-b) b
   rw [sub_add_cancel,abs_of_nonneg hb] at h'
   linarith [mul_le_mul_of_nonneg_right ht' hb]
 rw [show x*y-a*b=(x-a)*y+a*(y-b) by ring]
 apply (abs_add_le _ _).trans
 rw [abs_mul,abs_mul,abs_of_nonneg ha]
 apply le_trans (add_le_add (mul_le_mul hx hh (abs_nonneg _) (by positivity))
   (mul_le_mul_of_nonneg_left hy ha))
 exact le_of_eq (by ring)
lemma L78_m196 (p q:Block n→ℝ) (hq:∀ e,0≤q e)
   {t:ℝ} (ht:0≤t) (hp:∀ e,|p e-q e|≤t*q e)
   (S:Fam n) (hs:2*(S.card:ℝ)*t≤1):
   |allOn p S - allOn q S|≤(2*(S.card:ℝ)*t)*allOn q S:=by
 induction S using Finset.induction_on with
 | empty=>simp [allOn]
 | @insert x S hx ih=>
   rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one] at hs ⊢
   have hs':2*(S.card:ℝ)*t≤1:=by linarith
   have hh:=L78_m195 (hq x) (show 0≤allOn q S from
     prod_nonneg fun _ _=>hq _) ht hs' (hp x) (ih hs')
   rw [show 2*((S.card:ℝ)+1)*t=2*t+2*(S.card:ℝ)*t by ring]
   unfold allOn
   rw [prod_insert hx,prod_insert hx]
   exact hh
lemma L78_m197 {p q:Block n→ℝ} (hq:∀ e,0≤q e∧q e<1)
   {t:ℝ} (ht:0≤t) (ht':t≤1) {U V:Fam n}
   (hu:|allOn p U - allOn q U|≤t*allOn q U)
   (hv:|allOn p V - allOn q V|≤t*allOn q V)
   (hw:|allOn p (U∪V) - allOn q (U∪V)|≤t*allOn q (U∪V)):
   |(allOn p (U∪V) - allOn p U*allOn p V) -
     (allOn q (U∪V) - allOn q U*allOn q V)|≤4*t*allOn q (U∪V):=by
 have hU:0≤allOn q U:=prod_nonneg fun _ _=>(hq _).1
 have hV:0≤allOn q V:=prod_nonneg fun _ _=>(hq _).1
 have hprod:=L78_m195 hU hV ht ht' hu hv
 have hs:allOn q U*allOn q V≤allOn q (U∪V):=by
   rw [← L78_m177]
   exact mul_le_mul_of_nonneg_left
     (L78_m178 hq (fun _ he=>(Finset.mem_sdiff.mp he).1)) hU
 have hh:=hprod.trans (mul_le_mul_of_nonneg_left hs (by positivity))
 rw [abs_le] at hw hh ⊢
 constructor <;> linarith only [hw,hh]
lemma L78_m198 (hn:cutoff≤n) (h:Dense n b y) (H:Fam n) (R:Block n)
   {x a:ℝ} (ha:0≤a) (ha':a≤powN n (-8/10)) (hx:|x|≤powN n (-8/10)):
   let J:=clean (b-1) H R
   let p (e:Block n):=
     let v:=if e∈free H R then x else 0
     exp v/(1+exp v)
   let p' (e:Block n):=if e∈J then 1-exp (-a)
     else if e∈pairs (univ:Block n) then p e else 0
   let q (e:Block n):=if e∈J then a
     else if e∈pairs (univ:Block n) then (1:ℝ)/2 else 0
   (∀ e,0≤q e∧q e<1)∧(∀ S:Fam n,S.card≤3*(b.choose 2+1)→
     |allOn p' S - allOn q S|≤powN n (-7/10)*allOn q S):=by
 intro J p p' q
 let t:=powN n (-8/10)
 obtain ⟨_,hη,ht,ht',hk⟩:=L78_m108 hn h
 have hq (e:Block n):0≤q e∧q e<1:=by
   unfold q
   split_ifs <;> constructor <;> linarith
 have hh (e:Block n):|p' e-q e|≤(2*t)*q e:=by
   unfold p' q
   split
   · apply le_trans (L78_m137 ha ha' ht').2.2.1
     change a*t≤2*t*a
     have ht₀:0≤t:=ht
     linarith [mul_nonneg ha ht₀]
   split
   · have h₁:|if e∈free H R then x else 0|≤t:=by
       split
       · exact hx
       rw [abs_zero]
       exact ht
     apply (L78_m21 _).trans
     apply h₁.trans
     linarith
   norm_num
 refine ⟨hq,?_⟩
 intro S hs
 have hst:2*(S.card:ℝ)*(2*t)≤powN n (-7/10):=by
   apply le_trans _ hk
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
     (by exact_mod_cast hs) (by norm_num)) (mul_nonneg (by norm_num) ht)
 apply le_trans (L78_m196 p' q (fun e=>(hq e).1) (mul_nonneg (by norm_num) ht)
   hh S (hst.trans hη))
 exact mul_le_mul_of_nonneg_right hst (prod_nonneg fun _ _=>(hq _).1)
lemma L78_m199 (hn:cutoff≤n):
   4*powN n (-7/10)*powN n (6/10)+powN n (-6/100)≤eps n/100∧
   2*powN n (-6/100)≤powN n (-5/100):=by
 have hc:5≤powN n (1/1000):=L78_m65 hn (by norm_num)
 have h₁:5*powN n (-6/100)≤powN n (-5/100):=by
   apply le_trans (mul_le_mul_of_nonneg_right hc (L78_m47 _ _))
   rw [L78_m51 hn]
   exact L78_m50 hn (by norm_num)
 have h₂:=L78_m47 n (-6/100)
 refine ⟨?_,by linarith⟩
 rw [mul_assoc,L78_m51 hn]
 apply le_trans _ (L78_m53 hn)
 have h₃:=L78_m50 hn (by norm_num:(-7:ℝ)/10+6/10≤-6/100)
 have h₄:=L78_m50 hn (by norm_num:(-5:ℝ)/100≤-1/100)
 linarith only [h₁,h₃,h₄]
lemma L78_m200 (J S:Fam n) (a:ℝ):
   let q (e:Block n):=if e∈J then a else (1:ℝ)/2
   allOn q S=a^(S∩J).card/pwr (S\J).card:=by
 intro q
 have h₁:(∏ e∈S∩J,q e)=a^(S∩J).card:=by
   rw [← prod_const]
   exact prod_congr rfl fun e he=>if_pos (mem_inter.mp he).2
 have h₂:(∏ e∈S\J,q e)=((1:ℝ)/2)^(S\J).card:=by
   rw [← prod_const]
   exact prod_congr rfl fun e he=>if_neg (Finset.mem_sdiff.mp he).2
 unfold allOn
 rw [← prod_inter_mul_prod_sdiff S J q,h₁,h₂,div_pow,one_pow,pwr]
 ring
lemma L78_m201 (J S:Fam n) (a:ℝ)
   (hs:∀ e∈S,e∈J∨e.card=2):
   let q (e:Block n):=if e∈J then a
     else if e∈pairs (univ:Block n) then (1:ℝ)/2 else 0
   allOn q S=a^(S∩J).card/pwr (S\J).card:=by
 intro q
 apply Eq.trans _ (L78_m200 J S a)
 apply prod_congr rfl
 intro e he
 change q e=(if e∈J then a else (1:ℝ)/2)
 unfold q
 split
 · rfl
 next hn=>
   exact if_pos (mem_powersetCard.mpr
     ⟨subset_univ _,(hs e he).resolve_left hn⟩)
lemma L78_m202 (b L₀:ℕ) (g:ℕ→Block n):
   let c:=b-1
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F (U:Block n):=pairs U\(W∪inside H)
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   (∀ U,U∈tests b H↔∃ j,0≤j∧j<L₀∧g j=U)→
   (∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+T.card∧g j=U)→
   ∀ j<L₀+T.card,(E j).card≤b.choose 2+1∧
     ∀ e∈E j,e∈J∨e.card=2:=by
 intro c J T F E hb ht j hj
 have hs (U:Block n) (he:U.card≤b):(F U).card≤b.choose 2:=by
   have h':F U⊆pairs U:=fun _ h=>(Finset.mem_sdiff.mp h).1
   apply le_trans (card_le_card h')
   rw [pairs,card_powersetCard]
   exact Nat.choose_le_choose _ he
 have he (e:Block n) (h:e∈F (g j)):e.card=2:=
   (mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
 unfold E
 split
 next h=>
   have h₀:=(hb (g j)).mpr ⟨j,by omega,h,rfl⟩
   have hc:=(mem_powersetCard.mp (Finset.mem_sdiff.mp h₀).1).2
   exact ⟨(hs _ hc.le).trans (by omega),fun e he'=>.inr (he e he')⟩
 next h=>
   have h₀:=(ht (g j)).mpr ⟨j,by omega,hj,rfl⟩
   have h₁:g j∈J:=(mem_filter.mp h₀).1
   have hc:(g j).card=c:=(mem_powersetCard.mp (mem_filter.mp h₁).1).2
   constructor
   · apply le_trans (card_insert_le _ _)
     have hh:=hs (g j) (hc.le.trans (Nat.sub_le _ _))
     omega
   intro e he'
   rcases mem_insert.mp he' with rfl|hh
   · exact .inl h₁
   exact .inr (he e hh)
lemma L78_m203 {α:Type} {I:Finset α} (f g w:α→ℝ) (t:ℝ)
   (h:∀ i∈I,|f i-g i|≤t*w i):
   |(∑ i∈I,f i) - (∑ i∈I,g i)|≤t*∑ i∈I,w i:=by
 rw [← sum_sub_distrib,mul_sum]
 apply le_trans (abs_sum_le_sum_abs _ _)
 exact sum_le_sum h
lemma L78_m204 (hn:cutoff≤n) {A B S Q:ℝ}
   (ha:|A-B|≤4*powN n (-7/10)*S)
   (hb:|B-Q|≤powN n (-6/100))
   (hs:S≤powN n (6/10)):
   |A-Q|≤eps n/100:=by
 apply le_trans _ (L78_m199 hn).1
 apply (abs_sub_le A B Q).trans
 apply add_le_add _ hb
 exact ha.trans (mul_le_mul_of_nonneg_left hs (by unfold powN; positivity))
lemma L78_m205 (J:Fam n) (a:ℝ) (p q:Block n→ℝ)
   {d₀:ℕ} {η:ℝ} (hη:0≤η) (hη':η≤1)
   (hq:∀ e,0≤q e∧q e<1)
   (hp:∀ S:Fam n,S.card≤3*d₀→|allOn p S - allOn q S|≤η*allOn q S)
   (hw:∀ S:Fam n,(∀ e∈S,e∈J∨e.card=2)→
     allOn q S=a^(S∩J).card/pwr (S\J).card)
   (U V:Fam n) (hu:U.card≤d₀∧∀ e∈U,e∈J∨e.card=2)
   (hv:V.card≤d₀∧∀ e∈V,e∈J∨e.card=2):
   let w (S:Fam n):=a^(S∩J).card/pwr (S\J).card
   |(allOn p (U∪V) - allOn p U*allOn p V) -
     (w (U∪V) - w U*w V)|≤4*η*w (U∪V):=by
 intro w
 have hs:=card_union_le U V
 have hu':=hu.1
 have hv':=hv.1
 have huV:∀ e∈U∪V,e∈J∨e.card=2:=
   fun e he=>(mem_union.mp he).elim (hu.2 e) (hv.2 e)
 have he:=L78_m197 hq hη hη' (hp U (by omega)) (hp V (by omega)) (hp (U∪V) (by omega))
 rw [hw U hu.2,hw V hv.2,hw (U∪V) huV] at he
 exact he
lemma L78_m206 (J:Fam n) (a:ℝ) (p q:Block n→ℝ)
   {d₀:ℕ} {η:ℝ} (hη':η≤1)
   (hq:∀ e,0≤q e∧q e<1)
   (hp:∀ S:Fam n,S.card≤3*d₀→|allOn p S - allOn q S|≤η*allOn q S)
   (hw:∀ S:Fam n,(∀ e∈S,e∈J∨e.card=2)→
     allOn q S=a^(S∩J).card/pwr (S\J).card)
   (S:Fam n) (hs:S.card≤3*d₀) (hv:∀ e∈S,e∈J∨e.card=2):
   allOn p S≤2*(a^(S∩J).card/pwr (S\J).card):=by
 rw [← hw S hv]
 have h₀:0≤allOn q S:=prod_nonneg fun _ _=>(hq _).1
 linarith only [(abs_le.mp (hp S hs)).2,mul_le_mul_of_nonneg_right hη' h₀]
lemma L78_m207 (hn:cutoff≤n) {r B:ℝ}
   (hr:r^2≤2*B+powN n (-18/10)):
   powN n (1/2)*r≤n*B+1:=by
 let Z:=powN n (1/2)
 have hZ:Z*Z=(n:ℝ):=by
   unfold Z
   rw [L78_m51 hn,show (1:ℝ)/2+1/2=1 by norm_num,powN,Real.rpow_one]
 have hδ:(n:ℝ)*powN n (-18/10)≤1:=by
   rw [L78_m114 n,L78_m51 hn]
   apply le_trans (L78_m50 hn (by norm_num:(1:ℝ)+ -18/10≤0))
   rw [powN,Real.rpow_zero]
 have hs:=mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) n)
 change Z*r≤_
 linarith only [hs,hδ,sq_nonneg (Z*r-1),congrArg (fun t=>t*r^2) hZ]
lemma L78_m208 (hn:cutoff≤n) {p:Block n→ℝ} (hp:∀ e,0≤p e∧p e<1)
   {k:ℕ} (E:Fin k→Fam n) (U:Fam n)
   (D:Finset (Fin k))
   (hd:∀ d∈D,¬ Disjoint (E d) U)
   (hl:∀ d∈D,(allOn p (E d\U))^2≤powN n (-18/10)):
   let sel:=∑ d∈D,allOn p (U∪E d)
   let triples:=∑ d∈D,
     ∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p ((U∪E d)∪E e)
   powN n (1/2)*sel≤n*triples+allOn p U:=by
 intro sel triples
 let v (d:Fin k):=allOn p (E d\U)
 let r:=∑ d∈D,v d
 let B:=∑ d∈D,v d *
   (∑ e∈univ with e≠d∧¬ Disjoint (E e) (U∪E d),allOn p (E e\(U∪E d)))
 have hr:r^2≤2*B+powN n (-18/10):=L78_m179 hp E U D (L78_m47 _ _) hd hl
 have hU:0≤allOn p U:=prod_nonneg fun _ _=>(hp _).1
 have hh:allOn p U*r=sel∧allOn p U*B=triples:=L78_m180 p E U D D
 rw [← hh.1,← hh.2]
 linarith only [mul_le_mul_of_nonneg_left (L78_m207 hn hr) hU]
lemma L78_m209 (hn:cutoff≤n) (m:ℕ) (S T U:ℕ→ℝ)
   (hh:∀ j< m,powN n (1/2)*S j≤n*T j+U j)
   (ht:(∑ j∈range m,T j)≤powN n (-6/100))
   (hu:(∑ j∈range m,U j)≤4*n):
   (∑ j∈range m,S j)≤powN n (6/10):=by
 have hnp:=L78_m38 hn
 have h₀:powN n (-6/100)≤1:=by
   apply le_trans (L78_m50 hn (by norm_num:(-6:ℝ)/100≤0))
   rw [powN,Real.rpow_zero]
 have hc:5≤powN n (1/1000):=L78_m65 hn (by norm_num)
 apply le_of_mul_le_mul_left _ (show 0<powN n (1/2) by unfold powN; positivity)
 rw [mul_sum]
 calc
   _≤∑ j∈range m,((n:ℝ)*T j+U j):=
     sum_le_sum fun j hj=>hh j (mem_range.mp hj)
   _≤5*(n:ℝ):=by
     rw [sum_add_distrib,← mul_sum]
     linarith only [hu,mul_le_mul_of_nonneg_left (ht.trans h₀) hnp.le]
   _≤_:=by
     apply le_trans (mul_le_mul_of_nonneg_right hc hnp.le)
     rw [L78_m114 n,L78_m51 hn,L78_m51 hn]
     exact L78_m50 hn (by norm_num)
lemma L78_m210 (J S K:Fam n) (a:ℝ) (hs:Disjoint S J) (hk:K⊆J):
   a^((K∪S)∩J).card/pwr ((K∪S)\J).card=a^K.card*fair S:=by
 rw [union_inter_distrib_right,inter_eq_left.mpr hk,
   disjoint_iff_inter_eq_empty.mp hs,union_empty]
 have he:(K∪S)\J=S:=by
   ext e
   simp only [Finset.mem_sdiff,mem_union]
   exact ⟨fun h=>h.1.resolve_left (fun z=>h.2 (hk z)),
     fun h=>⟨Or.inr h,disjoint_left.mp hs h⟩⟩
 rw [he,fair,← mul_div_assoc,mul_one]
lemma L78_m211 (H W:Fam n) {c:ℕ} (hc:2<c):
   Disjoint (pairs X\(W∪inside H)) (clean c H R):=by
 apply disjoint_left.mpr
 intro e he he'
 have h₁:=(mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
 have h₂:=(mem_powersetCard.mp (mem_filter.mp he').1).2
 omega
lemma L78_m212 {c:ℕ} (hc:2<c) (H P:Fam n)
   {a:ℝ} (ha:0≤a):
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F (U:Block n):=pairs U\(W∪inside H)
   let q (e:Block n):=if e∈J then a else (1:ℝ)/2
   ∀ U∈T,allOn q (insert U (F U))≤2*a/pwr (c.choose 2):=by
 intro W J T F q U hu
 obtain ⟨hj,_,hm⟩:=mem_filter.mp hu
 have he:allOn q (insert U (F U))=a*fair (F U):=by
   rw [L78_m200 J _ a,← singleton_union,
     L78_m210 J _ _ a (L78_m211 H W hc) (singleton_subset_iff.mpr hj),
     card_singleton,pow_one]
 rw [he]
 exact (mul_le_mul_of_nonneg_left (L78_m189 hj hm) ha).trans
   (by rw [← mul_div_assoc,mul_comm])
lemma L78_m213 (hn:cutoff≤n) (h:Dense n b y)
    (hr:R.card=M) (H P:Fam n)
   {a:ℝ} (ha:0≤a) (hav:a*nu M (b-1)≤2*n)
   (L₀:ℕ) (g:ℕ→Block n):
   let c:=b-1
   let W:=inside P\inside H
   let J:=clean c H R
   let T:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
   let F (U:Block n):=pairs U\(W∪inside H)
   let q (e:Block n):=if e∈J then a else (1:ℝ)/2
   let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
   let m:=T.card
   (∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+m∧g j=U)→
   (∑ j∈range m,allOn q (E (L₀+j)))≤4*n:=by
 intro c W J T F q E m hg
 let z (j:ℕ):=allOn q (E (L₀+j))
 have hh (j:ℕ) (hj:j< m):z j≤2*a/pwr (c.choose 2):=by
   have hu:g (L₀+j)∈T:=(hg _).mpr ⟨L₀+j,Nat.le_add_right _ _,Nat.add_lt_add_left hj _,rfl⟩
   unfold z E
   rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ j))]
   exact L78_m212 (R:=R) (L78_m56 hn h) H P ha _ hu
 have hm:m≤M.choose c:=by
   have ht:T⊆J:=filter_subset _ _
   have hj:J⊆R.powersetCard c:=filter_subset _ _
   have hc:=(card_le_card ht).trans (card_le_card hj)
   rwa [card_powersetCard,hr] at hc
 apply le_trans (L78_m190 (by positivity:0≤2*a) hm hh)
 change a*nu M c≤_ at hav
 linarith only [hav]
lemma L78_m214 {s j:ℕ} (hx:X.card≤b*b):
   ((R.powersetCard j).filter (fun U=>(U∩X).card=s)).card≤
     R.card.choose (j-s)*(b*b)^s:=by
 let D:=(R.powersetCard (j-s)) ×ˢ (X.powersetCard s)
 have hs:((R.powersetCard j).filter (fun U=>(U∩X).card=s))⊆
     D.image (fun p=>p.1∪p.2):=by
   intro U hu
   obtain ⟨hr,he⟩:=mem_filter.mp hu
   obtain ⟨hh,hc⟩:=mem_powersetCard.mp hr
   have hi:=card_sdiff_add_card_inter U X
   refine mem_image.mpr ⟨(U\X,U∩X),mem_product.mpr
     ⟨mem_powersetCard.mpr ⟨fun _ h=>hh (Finset.mem_sdiff.mp h).1,by change (U\X).card=j-s; omega⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,he⟩⟩,?_⟩
   change U\X∪U∩X=U
   ext v
   simp only [Finset.mem_sdiff,mem_inter,mem_union]
   by_cases h:v∈X <;> simp [h]
 apply le_trans ((card_le_card hs).trans card_image_le)
 rw [card_product,card_powersetCard,card_powersetCard]
 exact Nat.mul_le_mul_left _ ((Nat.choose_le_choose s hx).trans (Nat.choose_le_pow _ _))
lemma L78_m215 {c t:ℕ}
   (hxy:(X∩Y).card≤2)
   (hx:4*(U∩X).card≤3*c) (hy:4*(U∩Y).card≤3*c)
   (ht:t≤3) (hs:t≤(U∩(X∪Y)).card):
   8*(pairs U∩(pairs X∪pairs Y)).card≤
     ((U∩(X∪Y)).card-t)*(3*c+24)+80:=by
 let i:=(U∩X).card
 let j:=(U∩Y).card
 let s:=(U∩(X∪Y)).card
 have hij:i+j≤ s+2:=by
   have he:=card_union_add_card_inter (U∩X) (U∩Y)
   have hd:(U∩X)∩(U∩Y)⊆X∩Y:=by
     intro v hv
     simp only [mem_inter] at hv ⊢
     exact ⟨hv.1.2,hv.2.2⟩
   have hh:=(card_le_card hd).trans hxy
   rw [← inter_union_distrib_left] at he
   unfold i j s
   omega
 have hix:i≤ s:=card_le_card (by intro v hv; simp only [mem_inter,mem_union] at *; exact ⟨hv.1,.inl hv.2⟩)
 have hjx:j≤ s:=card_le_card (by intro v hv; simp only [mem_inter,mem_union] at *; exact ⟨hv.1,.inr hv.2⟩)
 let d:=min (3*c) (4*s)
 have hd:d≤3*c:=min_le_left _ _
 have hd':d≤4*s:=min_le_right _ _
 have hi:4*i≤d:=le_min hx (by omega)
 have hj:4*j≤d:=le_min hy (by omega)
 have hz (v:ℕ) (hv:4*v≤d):8*v.choose 2≤v*d:=by
   have hh:=Nat.choose_succ_right_eq v 1
   rw [Nat.choose_one_right] at hh
   nlinarith only [hh,Nat.mul_le_mul_left (v-1) hv,Nat.mul_le_mul_right d (Nat.sub_le v 1)]
 have h₀:(pairs U∩(pairs X∪pairs Y)).card≤ i.choose 2+j.choose 2:=by
   rw [inter_union_distrib_left,L78_m158,L78_m158]
   apply le_trans (card_union_le _ _)
   simp only [i,j,pairs,card_powersetCard,le_refl]
 have ha:s-t+t=s:=Nat.sub_add_cancel hs
 have hb:s+2≤(s-t)+5:=by omega
 have he:d≤4*(s-t)+20:=by omega
 change _≤(s-t)*(3*c+24)+80
 have hf:(i+j)*d≤(s-t)*d+5*d:=by
   rw [← add_mul]
   exact Nat.mul_le_mul_right d (by omega)
 have hh:5*d≤24*(s-t)+80:=by omega
 nlinarith only [hf,hh,h₀,hz i hi,hz j hj,Nat.mul_le_mul_left (s-t) hd]
lemma L78_m216 (hn:cutoff≤n) (h:Dense n b y)
    {j t:ℕ}
   (hr:85*n≤100*R.card) (hj:j≤b) (ht:t≤3)
   (hx:X.card≤b) (hy:Y.card≤b) (hxy:(X∩Y).card≤2)
   (hh:∀ U∈T,U∈R.powersetCard j∧t≤(U∩(X∪Y)).card∧
     4*(U∩X).card≤3*(b-1)∧4*(U∩Y).card≤3*(b-1)):
   (∑ U∈T,fair (pairs U\(pairs X∪pairs Y)))≤
     nu R.card j*powN n (5/1000-(t:ℝ)):=by
 apply L78_m164 hn h hr hj ht (fun U=>(U∩(X∪Y)).card)
 · have hc:=L78_m56 hn h
   have hx':(X∪Y).card≤b*b:=(card_union_le _ _).trans (by
     nlinarith only [hx,hy,Nat.mul_le_mul_left b (show 2≤b by omega)])
   exact fun _=>L78_m214 hx'
 intro U hu
 obtain ⟨hU,hs,h₁,h₂⟩:=hh U hu
 exact ⟨hU,hs,(card_le_card inter_subset_left).trans
   (mem_powersetCard.mp hU).2.le,L78_m215 hxy h₁ h₂ ht hs⟩
lemma L78_m217 (hxy:(X∩Y).card≤2):
   ((U∩X).card - 2)*(U\X).card≤(pairs U\(pairs X∪pairs Y)).card:=by
 have he:=card_sdiff_add_card_inter (U∩X) Y
 have hf:((U∩X)∩Y).card≤2:=le_trans (card_le_card (show
     (U∩X)∩Y⊆X∩Y by
       intro v hv
       simp only [mem_inter] at hv ⊢
       exact ⟨hv.1.2,hv.2⟩)) hxy
 apply le_trans (Nat.mul_le_mul_right _ (show (U∩X).card - 2≤((U∩X)\Y).card by omega))
 rw [← card_product]
 apply card_le_card_of_injOn (fun p=>{p.1,p.2})
 · intro p h
   obtain ⟨h₁,h₂⟩:=mem_product.mp h
   obtain ⟨hx,hx'⟩:=mem_inter.mp (Finset.mem_sdiff.mp h₁).1
   obtain ⟨hy,hy'⟩:=Finset.mem_sdiff.mp h₂
   have hne:p.1≠p.2:=fun he=>hy' (he ▸ hx')
   refine Finset.mem_sdiff.mpr ⟨mem_powersetCard.mpr
     ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,card_pair hne⟩,?_⟩
   intro h'
   rcases mem_union.mp h' with hX|hY
   · exact hy' ((mem_powersetCard.mp hX).1 (by simp))
   exact (Finset.mem_sdiff.mp h₁).2 ((mem_powersetCard.mp hY).1 (by simp))
 intro p h q h' he
 obtain ⟨h₁,h₂⟩:=mem_product.mp h
 obtain ⟨h₃,h₄⟩:=mem_product.mp h'
 have hx:=(mem_inter.mp (Finset.mem_sdiff.mp h₁).1).2
 have hy:=(Finset.mem_sdiff.mp h₂).2
 have hx':=(mem_inter.mp (Finset.mem_sdiff.mp h₃).1).2
 have hy':=(Finset.mem_sdiff.mp h₄).2
 change ({p.1,p.2}:Block n)={q.1,q.2} at he
 have h₅:p.1∈({q.1,q.2}:Block n):=by rw [← he]; simp
 have h₆:p.2∈({q.1,q.2}:Block n):=by rw [← he]; simp
 simp only [mem_insert,mem_singleton] at h₅ h₆
 exact Prod.ext (h₅.resolve_right (fun h=>hy' (h ▸ hx)))
   (h₆.resolve_left (fun h=>hy (h.symm ▸ hx')))
lemma L78_m218 (hxy:(X∩Y).card≤2) (U:Block n):
   fair (pairs U\(pairs X∪pairs Y))≤1/pwr (((U∩X).card-2)*(U\X).card):=
 one_div_le_one_div_of_le (by unfold pwr; positivity)
   (pow_le_pow_right₀ (by norm_num) (L78_m217 hxy))
lemma L78_m219 {α:Type} {S:Finset α} {f:α→ℝ} (p:α→Prop)
   [DecidablePred p] {A B:ℝ}
   (ha:(∑ i∈S with p i,f i)≤A)
   (hb:(∑ i∈S with ¬ p i,f i)≤B):
   (∑ i∈S,f i)≤A+B:=by
 rw [← sum_filter_add_sum_filter_not S p f]
 exact add_le_add ha hb
lemma L78_m220 (hn:cutoff≤n) (h:Dense n b y)
    {j s t:ℕ}
   (hr:85*n≤100*R.card) (hj:b-1≤j) (hj':j≤b) (hs:s≤3) (ht:t≤2)
   (hx:X.card≤b) (hy:Y.card≤b) (hxy:(X∩Y).card≤2)
   (hh:∀ U∈T,U∈R.powersetCard j∧s≤(U∩(X∪Y)).card∧
     t≤(U\X).card∧t≤(U\Y).card):
   (∑ U∈T,fair (pairs U\(pairs X∪pairs Y)))≤
     nu R.card j*powN n (5/1000-(s:ℝ))+powN n (3/1000-994/1000*t):=by
 let p (U:Block n):=4*(U∩X).card≤3*(b-1)∧4*(U∩Y).card≤3*(b-1)
 apply L78_m219 p
 · apply L78_m216 hn h hr hj' hs hx hy hxy
   intro U hu
   obtain ⟨hU,hu'⟩:=mem_filter.mp hu
   exact ⟨(hh U hU).1,(hh U hU).2.1,hu'⟩
 refine le_trans ?_ (L78_m123 hn (x:=2/1000-994/1000*t) (y:=2/1000-994/1000*t)
   (by linarith) (by linarith))
 apply L78_m219 (fun U=>3*(b-1)<4*(U∩X).card)
 · apply L78_m170 hn h hj hj' ht hx _ (fun U _=>L78_m218 hxy U)
   intro U hu
   obtain ⟨hU,hu'⟩:=mem_filter.mp hu
   have h₁:=hh U (mem_filter.mp hU).1
   exact ⟨h₁.1,h₁.2.2.1,hu'⟩
 rw [union_comm (pairs X)]
 apply L78_m170 hn h hj hj' ht hy _ (fun U _=>L78_m218 (X:=Y) (Y:=X) (by rwa [inter_comm]) U)
 intro U hu
 obtain ⟨hU,hu'⟩:=mem_filter.mp hu
 obtain ⟨hv,hv'⟩:=mem_filter.mp hU
 have h₁:=hh U hv
 exact ⟨h₁.1,h₁.2.2.2,lt_of_not_ge (fun h=>hv' ⟨le_of_not_gt hu',h⟩)⟩
lemma L78_m221 (S T:Fam n):
   fair (S∪T)=fair S*fair (T\S):=by
 have hh:=card_union_add_card_inter T S
 have he:=card_sdiff_add_card_inter T S
 rw [union_comm S]
 unfold fair pwr
 rw [show (T∪S).card=S.card+(T\S).card by omega,pow_add,one_div_mul_one_div]
lemma L78_m222 (h:S⊆T):fair T≤fair S:=
 one_div_le_one_div_of_le (by unfold pwr; positivity)
   (pow_le_pow_right₀ (by norm_num) (card_le_card h))
lemma L78_m223 (S:Fam n):0≤fair S:=by unfold fair pwr; positivity
lemma L78_m224 (S T:Fam n):
   |fair (S∪T) - fair S*fair T|≤fair (S∪T):=by
 have hh:=mul_le_mul_of_nonneg_left (L78_m222 (show T\S⊆T from
   fun _ he=>(Finset.mem_sdiff.mp he).1)) (show 0≤fair S by unfold fair pwr; positivity)
 rw [← L78_m221] at hh
 rw [abs_of_nonneg (sub_nonneg.mpr hh)]
 exact sub_le_self _ (by unfold fair pwr; positivity)
lemma L78_m225 (h:(S\T).card≤1):
   fair T≤2*fair S:=by
 have hi:=card_sdiff_add_card_inter S T
 have hh:(S∩T).card≤T.card:=card_le_card inter_subset_right
 unfold fair pwr
 rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one,mul_comm,
   ← pow_succ]
 exact pow_le_pow_right₀ (by norm_num) (by omega)
lemma L78_m226 {S V:Fam n} (hs:S⊆pairs X∪pairs Y)
   (hv:(pairs U\V).card≤1):
   fair (S∪V)≤2*fair S*fair (pairs U\(pairs X∪pairs Y)):=by
 rw [L78_m221,mul_comm 2,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (L78_m223 _)
 apply L78_m225
 apply le_trans _ hv
 apply card_le_card
 intro e he
 obtain ⟨h₁,h₂⟩:=Finset.mem_sdiff.mp he
 obtain ⟨h₃,h₄⟩:=Finset.mem_sdiff.mp h₁
 exact Finset.mem_sdiff.mpr ⟨h₃,fun h=>h₂ (Finset.mem_sdiff.mpr ⟨h,fun h=>h₄ (hs h)⟩)⟩
lemma L78_m227 (hn:cutoff≤n) (h:Dense n b y)
    {j s t:ℕ} {a v w z:ℝ}
   (hr:85*n≤100*R.card) (hj:b-1≤j) (hj':j≤b) (hs:s≤3) (ht:t≤2)
   (hx:X.card≤b) (hy:Y.card≤b) (hxy:(X∩Y).card≤2)
   (hh:∀ U∈T,U∈R.powersetCard j∧s≤(U∩(X∪Y)).card∧
     t≤(U\X).card∧t≤(U\Y).card)
   (ha:0≤a) (ha':a≤powN n v) (hw:a*nu R.card j≤powN n w)
   (hz:w+(5/1000-s)+1/1000≤z)
   (hz':v+(3/1000-994/1000*t)+1/1000≤z):
   (∑ U∈T,a*fair (pairs U\(pairs X∪pairs Y)))≤powN n z:=by
 rw [← mul_sum]
 apply le_trans (mul_le_mul_of_nonneg_left (L78_m220 hn h hr hj hj' hs ht hx hy hxy hh) ha)
 rw [mul_add,← mul_assoc]
 apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hw (L78_m47 _ _))
   (mul_le_mul_of_nonneg_right ha' (L78_m47 _ _)))
 rw [L78_m51 hn,L78_m51 hn]
 exact L78_m123 hn hz hz'
lemma L78_m228 (hn:cutoff≤n) (h:Dense n b y)
   (hy:y≤46/100) {s t:ℕ} {z:ℝ}
   (hx:X.card≤b) (hs:s≤3) (ht:t≤2)
   (hh:∀ U∈T,U.card=b∧s≤(U∩X).card∧t≤(U\X).card)
   (hz:1466/1000-(s:ℝ)≤z) (hz':4/1000-994/1000*t≤z):
   (∑ U∈T,fair (pairs U\pairs X))≤powN n z:=by
 have hb:=L78_m56 hn h
 have hp:pairs (∅:Block n)=∅:=by simp [pairs]
 have hh':=L78_m227 (R:=univ) (Y:=∅) (a:=1) (j:=b)
   (v:=0) (w:=146/100) (T:=T) (z:=z) hn h (by simp; omega)
   (by omega) le_rfl hs ht hx (by simp) (by simp)
   (by
     intro U hu
     obtain ⟨h₁,h₂,h₃⟩:=hh U hu
     simp only [mem_powersetCard,subset_univ,union_empty,
       sdiff_empty,h₁,true_and]
     exact ⟨h₂,h₃,by omega⟩)
   (by norm_num) (by simp [powN])
   (by simp only [card_univ,Fintype.card_fin,one_mul,h.2.1]; exact L78_m50 hn (by linarith))
   (by linarith) (by linarith)
 simpa only [hp,union_empty,one_mul] using hh'
lemma L78_m229 (hn:cutoff≤n) (h:Dense n b y)
   {a:ℝ} (hav:a*nu M (b-1)≤2*n)
    (hr:R.card=M):
   a*nu R.card (b-1)≤powN n (1001/1000):=by
 rw [hr]
 apply hav.trans
 apply L78_m172 hn (x:=1/1000) (y:=1) _ (Real.rpow_one _).symm.le (by norm_num) (by positivity)
 exact le_trans (by norm_num) (L78_m113 hn h).2.2.2.2
lemma L78_m230 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) (hr:R.card=M)
    {s t:ℕ} {a z:ℝ}
   (ha:0≤a) (ha':a≤powN n (-8/10)) (hav:a*nu M (b-1)≤2*n)
   (hx:X.card≤b) (hs:s≤3) (ht:t≤2)
   (hh:∀ U∈T,U∈R.powersetCard (b-1)∧s≤(U∩X).card∧t≤(U\X).card)
   (hz:1007/1000-(s:ℝ)≤z) (hz':-796/1000-994/1000*t≤z):
   (∑ U∈T,a*fair (pairs U\pairs X))≤powN n z:=by
 have hb:=L78_m56 hn h
 have hp:pairs (∅:Block n)=∅:=by simp [pairs]
 have hv:=L78_m229 hn h hav hr
 have hh':=L78_m227 (R:=R) (Y:=∅) (T:=T) (z:=z) hn h
   (by rw [hr]; exact u.params.1) le_rfl (by omega) hs ht hx (by simp) (by simp)
   (by
     intro U hu
     obtain ⟨h₁,h₂,h₃⟩:=hh U hu
     have h₄:=(mem_powersetCard.mp h₁).2
     rw [union_empty,sdiff_empty]
     exact ⟨h₁,h₂,h₃,by omega⟩)
   ha ha' hv (by linarith) (by linarith)
 simpa only [hp,union_empty] using hh'
lemma L78_m231 (hn:cutoff≤n) (h:Dense n b y)
    {D T:Fam n} {j s:ℕ} {a x y' z:ℝ}
   (hr:85*n≤100*R.card) (hj:j≤b) (hs:s≤j)
   (hd:∀ e∈D,e.card=s) (hd':(D.card:ℝ)≤powN n x)
   (hh:∀ U∈T,U∈R.powersetCard j∧∃ e∈D,e⊆U)
   (ha:0≤a) (hv:a*nu R.card j≤powN n y')
   (hz:x+(y'+ -999/1000*(s:ℝ))≤z):
   (∑ U∈T,a*fair (pairs U))≤powN n z:=by
 have h₀:0≤a/pwr (j.choose 2):=by unfold pwr; positivity
 let A (e:Block n):=(R.powersetCard j).filter (fun U=>(U∩e).card=s)
 have hi (e:Block n) (he:e∈D):
     (∑ _U∈A e,a/pwr (j.choose 2))≤powN n (y'+ -999/1000*(s:ℝ)):=by
   have he':e.card≤b*b:=by
     rw [hd e he]
     exact (hs.trans hj).trans (by nlinarith [(L78_m42 hn h).1])
   have h₁:((A e).card:ℝ)≤(R.card.choose (j-s):ℝ)*((b:ℝ)*b)^s:=by
     exact_mod_cast L78_m214 (R:=R) (s:=s) (j:=j) he'
   rw [sum_const,nsmul_eq_mul]
   apply le_trans (mul_le_mul_of_nonneg_right (h₁.trans (L78_m116 hn h hr hj hs)) h₀)
   rw [show (R.card.choose j:ℝ)*powN n (-999/1000)^s*(a/pwr (j.choose 2))=
       a*nu R.card j*powN n (-999/1000)^s by rw [L78_m162]; ring]
   apply L78_m172 hn (y:=-999/1000*(s:ℝ)) hv _ le_rfl (by unfold powN; positivity)
   unfold powN
   rw [Real.rpow_mul_natCast (by positivity:(0:ℝ)≤n)]
 calc
   _≤∑ U∈T,∑ e∈D,if U∈A e then a/pwr (j.choose 2) else 0:=by
     apply sum_le_sum
     intro U hU
     obtain ⟨hu,e,he,hs'⟩:=hh U hU
     apply le_trans _ (single_le_sum (f:=fun e=>if U∈A e then a/pwr (j.choose 2) else 0)
       (fun _ _=>by split <;> first | exact h₀ | exact le_rfl) he)
     have he':U∈A e:=mem_filter.mpr ⟨hu,by rw [inter_eq_right.mpr hs',hd e he]⟩
     rw [if_pos he',fair,pairs,card_powersetCard,(mem_powersetCard.mp hu).2,
       ← mul_div_assoc,mul_one]
   _≤∑ _e∈D,powN n (y'+ -999/1000*(s:ℝ)):=by
     rw [sum_comm]
     apply sum_le_sum
     intro e he
     rw [← sum_filter]
     exact le_trans (sum_le_sum_of_subset_of_nonneg
       (show T.filter (fun U=>U∈A e)⊆A e from fun _ h=>(mem_filter.mp h).2)
       (fun _ _ _=>h₀)) (hi e he)
   _≤_:=by
     rw [sum_const,nsmul_eq_mul]
     exact L78_m172 hn hd' le_rfl hz (by unfold powN; positivity)
lemma L78_m232 {j:ℕ} {a:ℝ}
   (ha:0≤a) (ht:T⊆R.powersetCard j):
   (∑ U∈T,a*fair (pairs U))≤a*nu R.card j:=by
 apply le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _=>by unfold fair pwr; positivity))
 have he (U:Block n) (hU:U∈R.powersetCard j):
     a*fair (pairs U)=a/pwr (j.choose 2):=by
   rw [fair,pairs,card_powersetCard,(mem_powersetCard.mp hU).2,← mul_div_assoc,mul_one]
 rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,L78_m162]
 exact le_of_eq (by ring)
lemma L78_m233 {I J:Fam n} {f g:Block n→Block n→ℝ}
   (p q:Block n→Prop) (r:Block n→Block n→Prop)
   [DecidablePred p] [DecidablePred q] [∀ X,DecidablePred (r X)]
   (hg:∀ U∈I,∀ V∈J,0≤g U V)
   (he:∀ U∈I,∀ V∈J,f U V≠0→
     (p U∨q V∨r U V)∧|f U V|≤g U V)
   {x y z:ℝ}
   (hx:(∑ U∈I with p U,∑ V∈J,g U V)≤x)
   (hy:(∑ V∈J with q V,∑ U∈I,g U V)≤y)
   (hz:(∑ U∈I,∑ V∈J with r U V,g U V)≤z):
   |∑ U∈I,∑ V∈J,f U V|≤x+y+z:=by
 apply le_trans _ (add_le_add (add_le_add hx hy) hz)
 have hi (P:Prop) [Decidable P] (S:Fam n) (w:Block n→ℝ):
     (if P then ∑ i∈S,w i else 0)=∑ i∈S,if P then w i else 0:=by by_cases ht:P <;> simp [ht]
 simp only [sum_filter,hi]
 rw [sum_comm (s:=J) (t:=I)]
 simp only [← sum_add_distrib]
 apply le_trans (abs_sum_le_sum_abs _ _)
 apply sum_le_sum
 intro U hu
 apply le_trans (abs_sum_le_sum_abs _ _)
 apply sum_le_sum
 intro V hv
 have h₀:=hg U hu V hv
 by_cases h:f U V=0
 · rw [h,abs_zero]
   split_ifs <;> linarith
 obtain ⟨h₁,h₂⟩:=he U hu V hv h
 split_ifs <;> first | linarith | tauto
lemma L78_m234 (h:(X∩Y).card<2):
   Disjoint (pairs X) (pairs Y):=by
 apply disjoint_left.mpr
 intro e he he'
 have hs:e∈pairs (X∩Y):=by rw [← L78_m158]; exact mem_inter.mpr ⟨he,he'⟩
 obtain ⟨hi,hc⟩:=mem_powersetCard.mp hs
 have:=card_le_card hi
 omega
lemma L78_m235 (hd:Disjoint S T):
   fair (S∪T) - fair S*fair T=0:=by
 rw [L78_m221,sdiff_eq_self_of_disjoint hd.symm,sub_self]
lemma L78_m236 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
     (hx:X.card=b-1)
   (ht:∀ Y∈T,Y.card=b):
   (∑ Y∈T,if 2≤(X∩Y).card then fair (pairs X∪pairs Y) else 0)≤
     fair (pairs X)*powN n (-534/1000)∧
   (∑ Y∈T with 3≤(X∩Y).card∧¬ X⊆Y,
     if 2≤(X∩Y).card then fair (pairs X∪pairs Y) else 0)≤
     fair (pairs X)*powN n (-1534/1000):=by
 have hb:=L78_m56 hn h
 have h₁ (Y:Block n) (hY:Y∈T):(Y\X).card=(X\Y).card+1:=by
   have ha:=card_sdiff_add_card_inter X Y
   have hc:=card_sdiff_add_card_inter Y X
   rw [inter_comm] at hc
   have:=ht Y hY
   omega
 simp only [← sum_filter,L78_m221,← mul_sum]
 constructor
 · apply mul_le_mul_of_nonneg_left _ (L78_m223 _)
   apply L78_m228 (s:=2) (t:=1) hn h hy (by omega) (by omega) (by omega) _
     (by norm_num) (by norm_num)
   intro Y hY
   obtain ⟨hm,hi⟩:=mem_filter.mp hY
   rw [inter_comm,h₁ Y hm]
   exact ⟨ht Y hm,hi,by omega⟩
 apply mul_le_mul_of_nonneg_left _ (L78_m223 _)
 apply L78_m228 (s:=3) (t:=2) hn h hy (by omega) (by omega) (by omega) _
   (by norm_num) (by norm_num)
 intro Y hY
 obtain ⟨hm,hi,hj⟩:=mem_filter.mp (mem_filter.mp hY).1
 rw [inter_comm,h₁ Y hm]
 exact ⟨ht Y hm,hi,by have:=L78_m173 hj; omega⟩
lemma L78_m237 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
    (hw:(W.card:ℝ)≤powN n (1001/1000))
   (hw':∀ e∈W,e.card=2)
   (ht:∀ U∈T,U.card=b∧¬ Disjoint (pairs U) W):
   (∑ U∈T,fair (pairs U))≤powN n (463/1000):=by
 have hc:=L78_m56 hn h
 have hh:=L78_m231 (R:=univ) (T:=T) (j:=b)
   (a:=1) (y':=146/100) (z:=463/1000) hn h (by simp; omega) le_rfl (by omega)
   hw' hw (by
     intro U hu
     obtain ⟨hc,hd⟩:=ht U hu
     obtain ⟨e,he,he'⟩:=not_disjoint_iff.mp hd
     exact ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,e,he',
       (mem_powersetCard.mp he).1⟩)
   (by norm_num)
   (by simp only [card_univ,Fintype.card_fin,one_mul,h.2.1]; exact L78_m50 hn (by linarith))
   (by norm_num)
 simpa only [one_mul] using hh
lemma L78_m238
   (hd:Disjoint (pairs Y) W):pairs Y\(W∪inside H)=free H Y:=by
 ext e
 simp only [free,Finset.mem_sdiff,mem_union]
 exact ⟨fun h=>⟨h.1,fun he=>h.2 (.inr he)⟩,fun h=>⟨h.1,fun he=>
   he.elim (disjoint_left.mp hd h.1) h.2⟩⟩
lemma L78_m239 {U V S T:Fam n} (hu:(U\S).card≤1)
   (hv:(V\T).card≤1):
   |fair (S∪T) - fair S*fair T|≤4*fair (U∪V):=by
 apply (L78_m224 S T).trans
 have h₁:fair (S∪T)≤2*fair (U∪T):=by
   apply L78_m225
   apply le_trans _ hu
   apply card_le_card
   simp only [Finset.subset_iff,Finset.mem_sdiff,mem_union]
   tauto
 have h₂:fair (U∪T)≤2*fair (U∪V):=by
   apply L78_m225
   apply le_trans _ hv
   apply card_le_card
   simp only [Finset.subset_iff,Finset.mem_sdiff,mem_union]
   tauto
 linarith
lemma L78_m240 {c:ℕ} (hx:X∈clean c H R)
   (hm:(pairs X∩W).card≤1):
   (pairs X\(pairs X\(W∪inside H))).card≤1:=by
 apply le_trans _ hm
 apply card_le_card
 intro e he
 obtain ⟨he,h₁⟩:=Finset.mem_sdiff.mp he
 refine mem_inter.mpr ⟨he,?_⟩
 by_contra h'
 exact h₁ (Finset.mem_sdiff.mpr ⟨he,fun ht=>(mem_union.mp ht).elim h'
   (disjoint_left.mp (mem_filter.mp hx).2 he)⟩)
lemma L78_m241 (hn:cutoff≤n) (h:Dense n b y)
     (hx:X∈clean (b-1) H R)
   (hy:Y∈ordinary b H) {a:ℝ} (ha:0≤a):
   let F (Z:Block n):=pairs Z\(W∪inside H)
   let T:=(clean (b-1) H R).filter fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1
   let f:=(if X∈T∧Disjoint (pairs Y) W∧((Y∩X).card=2∨X⊆Y)
     then a*(fair (F X∪F Y) - fair (F X)*fair (F Y)) else 0) -
       a*(fair (pairs X∪free H Y) - fair (pairs X)*fair (free H Y))
   f≠0→(¬ Disjoint (pairs X) W∨¬ Disjoint (pairs Y) W∨
     3≤(X∩Y).card∧¬ X⊆Y)∧
     |f|≤8*a*(if 2≤(X∩Y).card then fair (pairs X∪pairs Y) else 0):=by
 intro F T f hf
 have hs:F X⊆pairs X:=fun _ he=>(Finset.mem_sdiff.mp he).1
 have hv:F Y⊆pairs Y:=fun _ he=>(Finset.mem_sdiff.mp he).1
 have hu:free H Y⊆pairs Y:=fun _ he=>(Finset.mem_sdiff.mp he).1
 have hi:2≤(X∩Y).card:=by
   by_contra hh
   have hd:=L78_m234 (lt_of_not_ge hh)
   apply hf
   simp only [f,L78_m235 (Disjoint.mono hs hv hd),L78_m235 (Disjoint.mono_right hu hd),
     mul_zero,ite_self,sub_zero]
 constructor
 · by_contra! hh
   obtain ⟨h₁,h₂,h₃⟩:=hh
   have hc:=L78_m56 hn h
   have ht:X∈T:=by
     have hm:=(mem_filter.mp hx).2
     refine mem_filter.mpr ⟨hx,?_,by rw [disjoint_iff_inter_eq_empty.mp h₁]; simp⟩
     intro h'
     have he:(pairs X).card=0:=card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
       fun e he=>(mem_union.mp (h' he)).elim (disjoint_left.mp h₁ he)
         (disjoint_left.mp hm he))
     rw [pairs,card_powersetCard,(mem_powersetCard.mp (mem_filter.mp hx).1).2] at he
     exact (Nat.choose_pos hc.le).ne' he
   have he:F X=pairs X:=by
     apply sdiff_eq_self_of_disjoint
     exact disjoint_union_right.mpr ⟨h₁,(mem_filter.mp hx).2⟩
   have hd:(Y∩X).card=2∨X⊆Y:=by
     rw [inter_comm]
     exact or_iff_not_imp_left.mpr fun h'=>h₃ (by omega)
   apply hf
   have he':F Y=free H Y:=L78_m238 h₂
   unfold f
   rw [if_pos ⟨ht,h₂,hd⟩,he,he',sub_self]
 rw [if_pos hi]
 have hY:(pairs Y\free H Y).card≤1:=by
   simpa only [empty_union,free] using
     (L78_m187 hy (by simp:Disjoint (pairs Y) (∅:Fam n))).2
 have h₁:=mul_le_mul_of_nonneg_left (L78_m239
   (show (pairs X\pairs X).card≤1 by simp) hY) ha
 have h₀:0≤a*fair (pairs X∪pairs Y):=by unfold fair pwr; positivity
 unfold f
 split
 next hh=>
   have h₂:=mul_le_mul_of_nonneg_left (L78_m239
     (L78_m240 hx (mem_filter.mp hh.1).2.2) (L78_m187 hy hh.2.1).2) ha
   change a*|fair (F X∪F Y)-fair (F X)*fair (F Y)|≤_ at h₂
   apply le_trans (abs_sub _ _)
   rw [abs_mul,abs_mul,abs_of_nonneg ha]
   linarith only [h₁,h₂]
 rw [zero_sub,abs_neg,abs_mul,abs_of_nonneg ha]
 linarith only [h₁,h₀]
lemma L78_m242 (hn:cutoff≤n) {f g:Block n→ℝ}
   {x y z:ℝ} (h:(∑ U∈T,f U)≤powN n x)
   (hh:∀ U∈T,g U≤f U*powN n y) (hz:x+y≤z):
   (∑ U∈T,g U)≤powN n z:=by
 apply le_trans (sum_le_sum hh)
 rw [← sum_mul]
 exact L78_m172 hn h le_rfl hz (L78_m47 _ _)
lemma L78_m243 (hx:X∈ordinary b T):
   X.card=b:=(mem_powersetCard.mp
     (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).2
lemma L78_m244 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) (hr:R.card=M)
   {a:ℝ} (ha:0≤a) (hav:a*nu M (b-1)≤2*n) {x z:ℝ}
   (hw:(W.card:ℝ)≤powN n x) (hw':∀ e∈W,e.card=2)
   (ht:∀ U∈T,U∈R.powersetCard (b-1)∧¬ Disjoint (pairs U) W)
   (hz:x-997/1000≤z):
   (∑ U∈T,a*fair (pairs U))≤powN n z:=by
 apply L78_m231 hn h (by rw [hr]; exact u.params.1) (Nat.sub_le b 1) (L78_m56 hn h).le
   hw' hw _ ha (L78_m229 hn h hav hr) (by push_cast; linarith)
 intro U hu
 obtain ⟨hc,hd⟩:=ht U hu
 obtain ⟨e,he,he'⟩:=not_disjoint_iff.mp hd
 exact ⟨hc,e,he',(mem_powersetCard.mp he).1⟩
lemma L78_m245 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
   (u:Batch n b k y H M K r) (hr:R.card=M)
   {a:ℝ} (ha:0≤a) (ha':a≤powN n (-8/10)) (hav:a*nu M (b-1)≤2*n)
    (hw:(W.card:ℝ)≤powN n (1001/1000)) (hw':∀ e∈W,e.card=2):
   let F (Z:Block n):=pairs Z\(W∪inside H)
   let J:=clean (b-1) H R
   let T:=J.filter fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1
   let f (X Y:Block n):=if X∈T∧Disjoint (pairs Y) W∧((Y∩X).card=2∨X⊆Y)
     then a*(fair (F X∪F Y) - fair (F X)*fair (F Y)) else 0
   |(∑ X∈J,∑ Y∈ordinary b H,f X Y) - a*centerB b H R|≤powN n (-3/10):=by
 intro F J T f
 let p (X:Block n):=¬Disjoint (pairs X) W
 let q (X Y:Block n):=3≤(X∩Y).card∧¬ X⊆Y
 let g (X Y:Block n):=8*a*(if 2≤(X∩Y).card then fair (pairs X∪pairs Y) else 0)
 have h₈:(8:ℝ)≤powN n (1/1000):=le_trans (by norm_num) (L78_m113 hn h).2.2.2.2
 have hj:J⊆R.powersetCard (b-1):=filter_subset _ _
 have ho (Y:Block n) (hY:Y∈ordinary b H):Y.card=b:=L78_m243 hY
 have hg (X:Block n) (hX:X∈J):
     (∑ Y∈ordinary b H,g X Y)≤(a*fair (pairs X))*powN n (-533/1000)∧
     (∑ Y∈ordinary b H with q X Y,g X Y)≤(a*fair (pairs X))*powN n (-1533/1000):=by
   obtain ⟨h₁,h₂⟩:=L78_m236 hn h hy (mem_powersetCard.mp (hj hX)).2 ho
   have hl {B z z':ℝ} (hb:B≤fair (pairs X)*powN n z) (hz:1/1000+z≤z'):
       8*a*B≤a*fair (pairs X)*powN n z':=by
     apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
     rw [show 8*a*(fair (pairs X)*powN n z)=a*fair (pairs X)*(8*powN n z) by ring]
     exact mul_le_mul_of_nonneg_left (L78_m172 hn h₈ le_rfl hz (by unfold powN; positivity))
       (by unfold fair pwr; positivity)
   unfold g q
   rw [← mul_sum,← mul_sum]
   exact ⟨hl h₁ (by norm_num),hl h₂ (by norm_num)⟩
 have h₁:(∑ X∈J with p X,∑ Y∈ordinary b H,g X Y)≤powN n (-52/100):=by
   apply L78_m242 (x:=4/1000) (y:=-533/1000) hn
     (L78_m244 hn h u hr ha hav hw hw' (fun U hU=>
       ⟨hj (mem_filter.mp hU).1,(mem_filter.mp hU).2⟩) (by norm_num))
     (fun X hX=>(hg X (mem_filter.mp hX).1).1) (by norm_num)
 have h₂:(∑ Y∈ordinary b H with p Y,∑ X∈J,g X Y)≤powN n (-32/100):=by
   apply L78_m242 hn (y:=-795/1000) (L78_m237 hn h hy hw hw' (fun V hV=>
     ⟨ho V (mem_filter.mp hV).1,(mem_filter.mp hV).2⟩)) _ (by norm_num)
   intro Y hY
   have hc:=ho Y (mem_filter.mp hY).1
   have hb:=L78_m230 (X:=Y) (s:=2) (t:=0) (z:=-796/1000)
     (T:=J.filter fun X=>2≤(X∩Y).card) hn h u hr ha ha' hav hc.le
     (by omega) (by omega) (fun U hU=>⟨hj (mem_filter.mp hU).1,
       (mem_filter.mp hU).2,Nat.zero_le _⟩) (by norm_num) (by norm_num)
   unfold g
   rw [← mul_sum,← sum_filter]
   simp_rw [union_comm _ (pairs Y),L78_m221]
   rw [← mul_sum]
   rw [← mul_sum] at hb
   rw [show 8*a*(fair (pairs Y)*(∑ X∈J with 2≤(X∩Y).card,fair (pairs X\pairs Y)))=
       fair (pairs Y)*(8*(a*(∑ X∈J with 2≤(X∩Y).card,fair (pairs X\pairs Y)))) by ring]
   exact mul_le_mul_of_nonneg_left (L78_m172 hn h₈ hb (by norm_num)
     (mul_nonneg ha (sum_nonneg fun _ _=>by unfold fair pwr; positivity)))
     (by unfold fair pwr; positivity)
 have h₃:=L78_m242 (z:=-52/100) hn
   ((L78_m232 ha hj).trans (L78_m229 hn h hav hr)) (fun X hX=>(hg X hX).2) (by norm_num)
 unfold J centerB
 simp only [mul_sum,← sum_sub_distrib]
 refine le_trans (L78_m233 p p q (I:=J) (J:=ordinary b H) (g:=g) ?_ ?_ h₁ h₂ h₃) ?_
 · intro X _ Y _
   unfold g fair pwr
   split <;> positivity
 · exact fun X hX Y hY=>L78_m241 (W:=W) hn h hX hY ha
 exact L78_m124 hn (L78_m123 hn (z:=-31/100) (by norm_num) (by norm_num))
   le_rfl (by norm_num) (by norm_num)
lemma L78_m246 (hn:cutoff≤n) (h:Dense n b y)
   (hx:X.card≤b):(X.card:ℝ)^3+(X.card:ℝ)^2+8≤powN n (1/1000):=by
 have hl:=(L78_m36 hn).1
 have hb:(X.card:ℝ)≤2*L n:=(Nat.cast_le.mpr hx).trans (L78_m42 hn h).2.1
 have ha:=pow_le_pow_left₀ (Nat.cast_nonneg X.card) hb 3
 have hc:=pow_le_pow_left₀ (Nat.cast_nonneg X.card) hb 2
 have hd:=mul_le_mul_of_nonneg_right (show 16≤L n by linarith)
   (show 0≤L n^3 from pow_nonneg (by linarith) _)
 have he:=mul_le_mul_of_nonneg_right (show 10≤L n by linarith) (sq_nonneg (L n))
 apply le_trans _ (L78_m52 hn 4 (by norm_num))
 nlinarith only [ha,hc,hd,he,hl]
lemma L78_m247 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) (hr:R.card=M)
   {a:ℝ} (ha:0≤a) (hav:a*nu M (b-1)≤2*n)
    {s:ℕ} {z:ℝ} (hs:s=2∨s=3) (hx:X.card≤b)
   (ht:∀ Y∈T,Y∈R.powersetCard (b-1)∧s≤(X∩Y).card)
   (hz:1002/1000-999/1000*(s:ℝ)≤z):
   (∑ Y∈T,a*fair (pairs Y))≤powN n z:=by
 have hc:=L78_m56 hn h
 have hd:((X.powersetCard s).card:ℝ)≤powN n (1/1000):=by
   rw [card_powersetCard]
   apply le_trans (show (X.card.choose s:ℝ)≤(X.card:ℝ)^s by exact_mod_cast Nat.choose_le_pow _ _)
   apply le_trans _ (L78_m246 hn h hx)
   rcases hs with rfl|rfl <;> linarith [sq_nonneg (X.card:ℝ),show 0≤(X.card:ℝ)^3 by positivity]
 apply L78_m231 hn h (by rw [hr]; exact u.params.1) (Nat.sub_le b 1) (by omega)
   (fun _ he=>(mem_powersetCard.mp he).2) hd _ ha (L78_m229 hn h hav hr) (by linarith)
 intro Y hY
 obtain ⟨hy,hi⟩:=ht Y hY
 obtain ⟨e,he₀⟩:=card_pos.mp (show 0<((X∩Y).powersetCard s).card by
   rw [card_powersetCard]; exact Nat.choose_pos hi)
 obtain ⟨he,he'⟩:=mem_powersetCard.mp he₀
 exact ⟨hy,e,mem_powersetCard.mpr ⟨fun _ h=>(mem_inter.mp (he h)).1,he'⟩,
   fun _ h=>(mem_inter.mp (he h)).2⟩
lemma L78_m248 (he:(X∩Y).card=2):
   fair (pairs X∪pairs Y)=2*fair (pairs X)*fair (pairs Y):=by
 rw [L78_m221,L78_m161,inter_comm,L78_m158,show (pairs (X∩Y)).card=(2:ℕ).choose 2 by rw [pairs,card_powersetCard,he]]
 rw [show pwr (Nat.choose 2 2)=2 by norm_num [pwr]]
 unfold fair
 ring
lemma L78_m249 (hn:cutoff≤n) (h:Dense n b y)
     (H:Fam n)
   (hx:X∈R.powersetCard (b-1)) (hy:Y∈R.powersetCard (b-1))
   {a:ℝ} (ha:0≤a):
   let W:=inside P\inside H
   let F (Z:Block n):=pairs Z\(W∪inside H)
   let T:=(clean (b-1) H R).filter fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1
   let f:=(if X∈T∧Y∈T∧(Y∩X).card=2
     then a*a*(fair (F X∪F Y) - fair (F X)*fair (F Y)) else 0) -
       a*fair (pairs X)*(a*fair (pairs Y))*d (X∩Y).card
   f≠0→(¬ Disjoint (pairs X) (W∪inside H)∨¬ Disjoint (pairs Y) (W∪inside H)∨
     3≤(X∩Y).card)∧
     |f|≤powN n (1/1000)*(a*fair (pairs X))*
       (if 2≤(X∩Y).card then a*fair (pairs Y) else 0):=by
 intro W F T f hf
 have hc:=L78_m56 hn h
 have hd:d 2=1:=by norm_num [d]
 have hi:2≤(X∩Y).card:=by
   by_contra! h'
   have hz:d (X∩Y).card=0:=by rw [d,Nat.choose_eq_zero_of_lt h',Nat.cast_zero]
   apply hf
   simp [f,inter_comm Y X,hz,show (X∩Y).card≠2 by omega]
 have hT (U:Block n) (hu:U∈R.powersetCard (b-1))
     (hu':Disjoint (pairs U) (W∪inside H)):U∈T∧F U=pairs U:=by
   obtain ⟨h₁,h₂⟩:=disjoint_union_right.mp hu'
   exact ⟨(L78_m128 (P:=P) (H:=H) hc hu).mpr ⟨h₂,by
     change (pairs U∩W).card≤1
     rw [disjoint_iff_inter_eq_empty.mp h₁]; simp⟩,sdiff_eq_self_of_disjoint hu'⟩
 constructor
 · by_contra! hh
   obtain ⟨h₁,h₂,h₃⟩:=hh
   have he:(X∩Y).card=2:=by omega
   obtain ⟨hX,hX'⟩:=hT X hx h₁
   obtain ⟨hY,hY'⟩:=hT Y hy h₂
   apply hf
   unfold f
   rw [inter_comm Y X,if_pos ⟨hX,hY,he⟩,he,hd,hX',hY',L78_m248 he]
   ring
 rw [if_pos hi]
 let v:=a*fair (pairs X)*(a*fair (pairs Y))
 have hv:0≤v:=by unfold v fair pwr; positivity
 have hb:(X∩Y).card≤b:=
   (card_le_card inter_subset_left).trans ((mem_powersetCard.mp hx).2.le.trans (Nat.sub_le _ _))
 have hl:8+d (X∩Y).card≤powN n (1/1000):=by
   linarith only [L78_m246 hn h hb,(L78_m54 (X∩Y).card).2.2,
     show 0≤((X∩Y).card:ℝ)^3 by positivity]
 rw [mul_assoc (powN n _)]
 apply le_trans _ (mul_le_mul_of_nonneg_right hl hv)
 unfold f
 apply le_trans (abs_sub _ _)
 rw [abs_of_nonneg (mul_nonneg hv (L78_m54 _).2.1),add_mul,mul_comm (d _) v]
 apply add_le_add_left
 split
 next hh=>
   have hx':=mem_filter.mp hh.1
   have hy':=mem_filter.mp hh.2.1
   have h₁:=L78_m239 (L78_m240 hx'.1 hx'.2.2) (L78_m240 hy'.1 hy'.2.2)
   rw [L78_m248 (by rw [inter_comm]; exact hh.2.2)] at h₁
   rw [abs_mul,abs_of_nonneg (mul_nonneg ha ha)]
   apply le_trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha ha))
   unfold v
   exact le_of_eq (by ring)
 rw [abs_zero]
 positivity
lemma L78_m250 {c:ℕ} (hc:2≤c) (hr:2≤R.card) (a:ℝ):
   (∑ X∈R.powersetCard c,∑ Y∈R.powersetCard c,
     a*fair (pairs X)*(a*fair (pairs Y))*d (X∩Y).card)=
   (a*nu R.card c*d c/d R.card)^2*d R.card:=by
 let v:=a/pwr (c.choose 2)
 have he (X:Block n) (hX:X∈R.powersetCard c):a*fair (pairs X)=v:=by
   rw [fair,pairs,card_powersetCard,(mem_powersetCard.mp hX).2,← mul_div_assoc,mul_one]
 have hh (X:Block n) (hX:X∈R.powersetCard c):
     (∑ Y∈R.powersetCard c,a*fair (pairs X)*(a*fair (pairs Y))*d (X∩Y).card)=
       v*v*((R.card.choose c:ℝ)*(d c*d c/d R.card)):=by
   have hs:pairs X⊆pairs R:=by
     intro e he
     obtain ⟨h₁,h₂⟩:=mem_powersetCard.mp he
     exact mem_powersetCard.mpr ⟨Finset.Subset.trans h₁ (mem_powersetCard.mp hX).1,h₂⟩
   have ht:=L78_m118 R (pairs X) hs hc hr
   rw [show ((pairs X).card:ℝ)=d c by rw [pairs,card_powersetCard,(mem_powersetCard.mp hX).2,d]] at ht
   rw [← ht,mul_sum]
   apply sum_congr rfl
   intro Y hY
   rw [he X hX,he Y hY,L78_m158,inter_comm Y X,pairs,card_powersetCard,d]
 rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_powersetCard,L78_m162]
 have hd:0<d R.card:=by unfold d; exact_mod_cast Nat.choose_pos hr
 unfold v
 field_simp
lemma L78_m251 (hn:cutoff≤n) (h:Dense n b y)
   (u:Batch n b k y H M K r) (hr:R.card=M)
    (hp:P∈shapes R K (b-1) r)
   {a:ℝ} (ha:0≤a) (hav:a*nu M (b-1)≤2*n):
   let c:=b-1
   let W:=inside P\inside H
   let F (Z:Block n):=pairs Z\(W∪inside H)
   let T:=(clean c H R).filter fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1
   let f (X Y:Block n):=if X∈T∧Y∈T∧(Y∩X).card=2
     then a*a*(fair (F X∪F Y) - fair (F X)*fair (F Y)) else 0
   |(∑ X∈R.powersetCard c,∑ Y∈R.powersetCard c,f X Y) -
     (a*nu M c*d c/d M)^2*d M|≤powN n (-3/10):=by
 intro c W F T f
 let I:=R.powersetCard c
 let p (X:Block n):=¬Disjoint (pairs X) (W∪inside H)
 let q (X Y:Block n):=3≤(X∩Y).card
 let g (X Y:Block n):=powN n (1/1000)*(a*fair (pairs X))*
   (if 2≤(X∩Y).card then a*fair (pairs Y) else 0)
 have h₀ (X:Block n) (hX:X∈I):X.card≤b:=
   (mem_powersetCard.mp hX).2.le.trans (Nat.sub_le _ _)
 have h₁:(∑ X∈I with p X,∑ Y∈I,g X Y)≤powN n (-4/10):=by
   have hw:((W∪inside H).card:ℝ)≤powN n (1521/1000):=by
     apply le_trans (show ((W∪inside H).card:ℝ)≤W.card+((inside H).card:ℝ)
       by exact_mod_cast card_union_le _ _)
     exact L78_m124 hn (L78_m68 hn h u hp).1 (L78_m60 hn h u) (by norm_num) (by norm_num)
   have hw' (e:Block n) (he:e∈W∪inside H):e.card=2:=by
     rcases mem_union.mp he with h₁|h₂
     · obtain ⟨_,_,hi⟩:=mem_biUnion.mp (Finset.mem_sdiff.mp h₁).1
       exact (mem_powersetCard.mp hi).2
     obtain ⟨_,_,hi⟩:=mem_biUnion.mp h₂
     exact (mem_powersetCard.mp hi).2
   apply L78_m242 hn (y:=-995/1000)
     (L78_m244 (z:=524/1000) hn h u hr ha hav hw hw' (fun _ h=>mem_filter.mp h)
       (by norm_num)) _ (by norm_num)
   intro X hX
   unfold g
   rw [← mul_sum,← sum_filter,mul_comm (powN n _),mul_assoc]
   apply mul_le_mul_of_nonneg_left _ (by unfold fair pwr; positivity)
   apply L78_m172 hn le_rfl (L78_m247 (z:=-996/1000) hn h u hr ha hav
     (Or.inl rfl) (h₀ X (mem_filter.mp hX).1) (fun _ h=>mem_filter.mp h) (by norm_num))
     (by norm_num)
   exact sum_nonneg fun _ _=>by unfold fair pwr; positivity
 have h₂:(∑ Y∈I with p Y,∑ X∈I,g X Y)≤powN n (-4/10):=by
   have he (X Y:Block n):g X Y=g Y X:=by
     unfold g
     rw [inter_comm Y X]
     split <;> ring
   apply le_trans _ h₁
   exact sum_le_sum fun Y _=>sum_le_sum fun X _=>(he X Y).le
 have h₃:(∑ X∈I,∑ Y∈I with q X Y,g X Y)≤powN n (-4/10):=by
   apply L78_m242 hn (y:=-1994/1000)
     ((L78_m232 ha (Finset.Subset.refl I)).trans (L78_m229 hn h hav hr)) _ (by norm_num)
   intro X hX
   unfold g
   rw [← mul_sum,← sum_filter,mul_comm (powN n _),mul_assoc]
   apply mul_le_mul_of_nonneg_left _ (by unfold fair pwr; positivity)
   apply L78_m172 hn le_rfl (L78_m247 (z:=-1995/1000) hn h u hr ha hav
     (Or.inr rfl) (h₀ X hX) (fun _ h=>mem_filter.mp (mem_filter.mp h).1) (by norm_num))
     (by norm_num)
   exact sum_nonneg fun _ _=>by unfold fair pwr; positivity
 have hm:2≤R.card:=by
   have ht:=u.params.1
   have hn':10≤n:=by exact_mod_cast (show (10:ℝ)≤n by linarith [(L78_m36 hn).2])
   omega
 have he:=L78_m250 (L78_m56 hn h).le hm a
 rw [hr] at he
 unfold c
 rw [← he]
 simp only [← sum_sub_distrib]
 refine le_trans (L78_m233 p p q (I:=I) (J:=I) (g:=g) ?_ ?_ h₁ h₂ h₃) ?_
 · intro X _ Y _
   unfold g fair pwr powN
   split <;> positivity
 · exact fun X hX Y hY=>L78_m249 (P:=P) hn h H hX hY ha
 exact L78_m124 hn (L78_m123 hn (z:=-39/100) (by norm_num) (by norm_num))
   le_rfl (by norm_num) (by norm_num)
lemma L78_m252 {m:ℕ} (f:ℕ→ℝ):
   (∑ i:Fin m,f i.val)=∑ i∈range m,f i:=by
 apply sum_bij (fun i _=>i.val)
 · exact fun i _=>mem_range.mpr i.isLt
 · exact fun _ _ _ _ h=>Fin.ext h
 · exact fun i h=>⟨⟨i,mem_range.mp h⟩,mem_univ _,rfl⟩
 exact fun _ _=>rfl
lemma L78_m253 {L₀:ℕ} {g:ℕ→Block n}
   (hg:∀ U,U∈T↔∃ j,L₀≤j∧j<L₀+T.card∧g j=U)
   {i j:ℕ} (hi:i<T.card) (hj:j<T.card)
   (he:g (L₀+i)=g (L₀+j)):i=j:=by
 exact (L78_m132 hg).2 (mem_range.mpr hi) (mem_range.mpr hj) he
lemma L78_m254 (m:ℕ) (f:ℕ→ℕ→ℝ)
   (hs:∀ i< m,∀ j< m,f i j=f j i) (hd:∀ i< m,f i i=0):
   (∑ i∈range m,∑ j∈range i,f i j)=
     (∑ i∈range m,∑ j∈range m,f i j)/2:=by
 induction m with
 | zero=>simp
 | succ m ih=>
   have he:=ih (fun i hi j hj=>hs i (by omega) j (by omega)) (fun i hi=>hd i (by omega))
   have hh:(∑ i∈range m,f i m)=∑ i∈range m,f m i:=
     sum_congr rfl (fun i hi=>hs i (by have:=mem_range.mp hi; omega) m (by omega))
   rw [sum_range_succ,sum_range_succ,he]
   simp only [sum_range_succ (n:=m),sum_add_distrib,hd m (by omega),hh]
   ring
lemma L78_m255 (J:Fam n) (a:ℝ) (X Y:Fam n) (p:Prop) [Decidable p]:
   let w (S:Fam n):=a^(S∩J).card/pwr (S\J).card
   (if (¬Disjoint Y X)∧p then w (X∪Y) - w X*w Y else 0)=
   (if p then w (X∪Y) - w X*w Y else 0):=by
 intro w
 by_cases hd:Disjoint Y X
 · let q (e:Block n):=if e∈J then a else (1:ℝ)/2
   have hw (S:Fam n):allOn q S=w S:=L78_m200 J S a
   have he:w (X∪Y)=w X*w Y:=by
     rw [← hw,← hw,← hw,allOn,allOn,allOn,prod_union hd.symm]
   simp [he]
 simp [hd]
lemma L78_m256 {J S T:Fam n} {a:ℝ}
   (hs:Disjoint S J) (ht:Disjoint T J) (hx:X∈J):
   let w (U:Fam n):=a^(U∩J).card/pwr (U\J).card
   (w (insert X S∪T) - w (insert X S)*w T=
       a*(fair (S∪T)-fair S*fair T))∧
   (∀ Y∈J,X≠Y→w (insert X S∪insert Y T) - w (insert X S)*w (insert Y T)=
       a*a*(fair (S∪T)-fair S*fair T)):=by
 intro w
 have he {A B:Fam n} (h:Disjoint A J) (h':B⊆J):
     w (B∪A)=a^B.card*fair A:=L78_m210 J A B a h h'
 have h₀ {Z:Block n} {A:Fam n} (hz:Z∈J) (hd:Disjoint A J):
     w (insert Z A)=a*fair A:=by
   simpa using he hd (singleton_subset_iff.mpr hz)
 have h₁:w T=fair T:=by simpa using he ht (empty_subset J)
 have h₂:=disjoint_union_left.mpr ⟨hs,ht⟩
 constructor
 · rw [h₀ hx hs,h₁,insert_union,h₀ hx h₂]
   ring
 intro Y hy hne
 have h₃:w (insert X S∪insert Y T)=a*a*fair (S∪T):=by
   rw [show insert X S∪insert Y T=({X,Y}:Fam n)∪(S∪T) by
     ext e; simp only [mem_union,mem_insert,mem_singleton]; tauto]
   rw [he h₂ (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩),
     card_pair hne,pow_two]
 rw [h₃,h₀ hx hs,h₀ hy ht]
 ring
lemma L78_m257 {B T:Fam n} {g:ℕ→Block n}
   (hg₀:∀ U,U∈B↔∃ j,0≤j∧j<B.card∧g j=U)
   (hg₁:∀ U,U∈T↔∃ j,B.card≤j∧j<B.card+T.card∧g j=U)
   (f G:Block n→Block n→ℝ)
   (hs:∀ X∈T,∀ Y∈T,G X Y=G Y X) (hd:∀ X∈T,G X X=0)
   (v:ℕ→ℝ)
   (he:∀ j<T.card,∃ F:ℕ→ℝ,v j=∑ i:Fin (B.card+j),F i.val∧
     (∀ i<B.card,F i=f (g (B.card+j)) (g i))∧
     (∀ i<j,F (B.card+i)=G (g (B.card+j)) (g (B.card+i)))):
   (∑ j∈range T.card,v j)=
     (∑ X∈T,∑ Y∈B,f X Y)+(∑ X∈T,∑ Y∈T,G X Y)/2:=by
 let Z (i:ℕ):=g (B.card+i)
 have hz (i:ℕ) (hi:i<T.card):Z i∈T:=
   (hg₁ _).mpr ⟨B.card+i,by omega,by omega,rfl⟩
 have hh (j:ℕ) (hj:j∈range T.card):
     v j=(∑ Y∈B,f (Z j) Y)+∑ i∈range j,G (Z j) (Z i):=by
   obtain ⟨F,h₁,h₂,h₃⟩:=he j (mem_range.mp hj)
   rw [h₁,L78_m252,sum_range_add]
   congr 1
   · have h₀:=L78_m133 (L₀:=0) (T:=B) (g:=g) (by simpa using hg₀) (f (Z j))
     simp only [Nat.zero_add] at h₀
     rw [← h₀]
     exact sum_congr rfl (fun i hi=>h₂ i (mem_range.mp hi))
   exact sum_congr rfl (fun i hi=>h₃ i (mem_range.mp hi))
 have h₁:=L78_m254 T.card (fun i j=>G (Z i) (Z j))
   (fun i hi j hj=>hs _ (hz i hi) _ (hz j hj)) (fun i hi=>hd _ (hz i hi))
 rw [sum_congr rfl hh,sum_add_distrib,h₁]
 unfold Z
 rw [L78_m133 hg₁ (fun X=>∑ Y∈B,f X Y)]
 congr 2
 rw [L78_m133 hg₁ (fun X=>∑ j∈range T.card,G X (g (B.card+j)))]
 exact sum_congr rfl (fun X _=>L78_m133 hg₁ (G X))
lemma L78_m258 {f:Block n→ℝ}
   (hs:S⊆T) (hf:∀ X∈T,X∉S→f X=0):
   (∑ X∈S,f X)=∑ X∈T,f X:=sum_subset hs hf
lemma L78_m259 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
     (hp:P∈shapes R K (b-1) r)
   (ht:∀ U∈T,U.card=b∧¬Disjoint (pairs U) (inside P)∧
     ∀ X∈P,4*(U∩X).card≤3*(b-1)):
   (∑ U∈T,fair (pairs U\inside P))≤powN n (465/1000):=by
 let V:=(univ:Block n)
 have he:V.card=n:=by simp [V]
 apply le_trans _ (show nu V.card b*powN n (5/1000-((1:ℕ):ℝ))≤powN n (465/1000) by
   rw [he,h.2.1,L78_m51 hn]; exact L78_m50 hn (by push_cast; linarith only [hy]))
 apply L78_m165 hn h hp (by omega) (Nat.sub_le b 1) le_rfl (by omega)
 intro U hu
 obtain ⟨hb,hd,hl⟩:=ht U hu
 obtain ⟨e,he,he'⟩:=not_disjoint_iff.mp hd
 exact ⟨mem_powersetCard.mpr ⟨subset_univ _,hb⟩,
   card_pos.mpr ⟨e,mem_inter.mpr ⟨he,he'⟩⟩,hl⟩
lemma L78_m260 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
     (hp:P∈shapes R K (b-1) r)
   (ht:∀ U∈T,U.card=b∧¬Disjoint (pairs U) (inside P)):
   (∑ U∈T,fair (pairs U\inside P))≤powN n (1/2):=by
 have hc:=L78_m56 hn h
 have hh:=L78_m17 hp
 have hs (X:Block n) (hX:X∈P):=(hh.1.2.2.2 X hX).2
 let p (U X:Block n):=4*(U∩X).card≤3*(b-1)
 apply le_trans _ (L78_m123 hn (x:=465/1000) (y:=8/1000) (by norm_num) (by norm_num))
 apply L78_m219 (fun U=>∀ X∈P,p U X)
 · apply L78_m259 hn h hy hp
   intro U hu
   obtain ⟨hu,hi⟩:=mem_filter.mp hu
   exact ⟨(ht U hu).1,(ht U hu).2,hi⟩
 apply L78_m174 (V:=univ) (j:=b) hn h hp (Nat.sub_le b 1) le_rfl
 intro U hu
 obtain ⟨hu,hi⟩:=mem_filter.mp hu
 have hb:=(ht U hu).1
 refine ⟨mem_powersetCard.mpr ⟨subset_univ _,hb⟩,?_,hi⟩
 intro X hX he
 have:=card_le_card he
 have:=hs X hX
 omega
lemma L78_m261 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
   (u:Batch n b k y H M K r)
   (hp:P∈shapes R K (b-1) r) (had:admB b H P):
   let W:=inside P\inside H
   let F (U:Block n):=pairs U\(W∪inside H)
   let B:=(tests b H).filter (fun U=>¬ (U∈ordinary b H∧Disjoint (pairs U) W))
   (∑ Z∈B,fair (F Z))≤powN n (57/100):=by
 intro W F B
 let E:=exceptional b H
 have he (U:Block n):F U=free H U\W:=by
   ext e
   simp only [F,free,Finset.mem_sdiff,mem_union]
   tauto
 apply le_trans _ (L78_m123 hn (x:=561/1000) (y:=501/1000) (by norm_num) (by norm_num))
 apply L78_m219 (fun U=>U∈E)
 · apply le_trans _ (L78_m123 hn (x:=-1/10) (y:=56/100) (by norm_num) (by norm_num))
   apply L78_m219 (fun U=>¬ Disjoint (free H U) W)
   · apply le_trans _ had.2.2.1
     simp_rw [he]
     apply sum_le_sum_of_subset_of_nonneg
     · intro U hu
       obtain ⟨hu,hd⟩:=mem_filter.mp hu
       exact mem_filter.mpr ⟨(mem_filter.mp hu).2,hd⟩
     exact fun _ _ _=>L78_m223 _
   apply le_trans _ u.hg.1.2.2
   apply L78_m171 (fun _ _=>L78_m223 _)
   intro U hu _
   obtain ⟨hu,hd⟩:=mem_filter.mp hu
   exact ⟨(mem_filter.mp hu).2,by rw [he,sdiff_eq_self_of_disjoint (not_not.mp hd)]⟩
 let T:=B.filter (fun U=>U∉E)
 have ho (U:Block n) (hu:U∈T):U∈ordinary b H∧¬Disjoint (pairs U) (inside P):=by
   obtain ⟨hu,hE⟩:=mem_filter.mp hu
   obtain ⟨ht,hd⟩:=mem_filter.mp hu
   have hU:U∈ordinary b H:=Finset.mem_sdiff.mpr ⟨ht,hE⟩
   exact ⟨hU,fun h'=>hd ⟨hU,Disjoint.mono_right (fun _ he=>(Finset.mem_sdiff.mp he).1) h'⟩⟩
 calc
   _≤∑ U∈T,2*fair (pairs U\inside P):=by
     apply sum_le_sum
     intro U hu
     apply L78_m225
     apply le_trans _ (L78_m187 (ho U hu).1 (by simp:Disjoint (pairs U) (∅:Fam n))).2
     apply card_le_card
     simp only [F,W,Finset.subset_iff,Finset.mem_sdiff,mem_union,notMem_empty]
     tauto
   _≤_:=by
     rw [← mul_sum]
     exact L78_m172 hn (le_trans (by norm_num) (L78_m113 hn h).2.2.2.2)
       (L78_m260 hn h hy hp (fun U hu=>⟨L78_m243 (ho U hu).1,(ho U hu).2⟩))
       (by norm_num) (sum_nonneg fun _ _=>L78_m223 _)
lemma L78_m262 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
   (u:Batch n b k y H M K r) (hr:R.card=M)
   {a:ℝ} (ha:0≤a) (ha':a≤powN n (-8/10)) (hav:a*nu M (b-1)≤2*n)
    (hx:X.card≤b) (hy':Y.card≤b) (hxy:(X∩Y).card≤2)
   {D:Fam n} {p:Block n→ℝ} {s t v:ℕ}
   (hs:s≤3) (ht:t≤2) (hv:v≤2)
   (hd:∀ Z∈D,s≤(Z∩(X∪Y)).card∧
     ((Z.card=b∧p Z=1∧t≤(Z\X).card∧t≤(Z\Y).card)∨
     (Z∈R.powersetCard (b-1)∧p Z=a∧v≤(Z\X).card∧v≤(Z\Y).card)))
   {z:ℝ} (hz:1467/1000-s≤z) (hz':5/1000-994/1000*t≤z)
   (hz'':-795/1000-994/1000*v≤z):
   (∑ Z∈D,p Z*fair (pairs Z\(pairs X∪pairs Y)))≤powN n z:=by
 have hc:=L78_m56 hn h
 apply le_trans _ (L78_m123 hn (x:=z-1/1000) (y:=z-1/1000) (by linarith) (by linarith))
 apply L78_m219 (fun Z=>Z.card=b)
 · let B:=D.filter (fun Z=>Z.card=b)
   have hh (Z:Block n) (hZ:Z∈B):
       Z.card=b∧p Z=1∧t≤(Z\X).card∧t≤(Z\Y).card:=by
     obtain ⟨hZ,hb⟩:=mem_filter.mp hZ
     exact (hd Z hZ).2.resolve_right (fun h=>
       by have:=(mem_powersetCard.mp h.1).2; omega)
   have he (Z:Block n) (hZ:Z∈B):
       p Z*fair (pairs Z\(pairs X∪pairs Y))=1*fair (pairs Z\(pairs X∪pairs Y)):=
     congrArg (fun x=>x*_) (hh Z hZ).2.1
   rw [sum_congr rfl he]
   apply L78_m227 (R:=univ) (j:=b) (v:=0) (w:=146/100) hn h
     (by simp; omega) (by omega) le_rfl hs ht hx hy' hxy _ (by norm_num)
     (by simp [powN]) _ (by linarith) (by linarith)
   · intro Z hZ
     exact ⟨mem_powersetCard.mpr ⟨subset_univ _,(hh Z hZ).1⟩,
       (hd Z (mem_filter.mp hZ).1).1,(hh Z hZ).2.2⟩
   simp only [card_univ,Fintype.card_fin,one_mul,h.2.1]
   exact L78_m50 hn (by linarith)
 let B:=D.filter (fun Z=>Z.card≠b)
 have hh (Z:Block n) (hZ:Z∈B):
     Z∈R.powersetCard (b-1)∧p Z=a∧v≤(Z\X).card∧v≤(Z\Y).card:=
   (hd Z (mem_filter.mp hZ).1).2.resolve_left (fun h=>(mem_filter.mp hZ).2 h.1)
 have he (Z:Block n) (hZ:Z∈B):
     p Z*fair (pairs Z\(pairs X∪pairs Y))=a*fair (pairs Z\(pairs X∪pairs Y)):=
   congrArg (fun x=>x*_) (hh Z hZ).2.1
 rw [sum_congr rfl he]
 apply L78_m227 hn h (by rw [hr]; exact u.params.1) le_rfl (Nat.sub_le _ _) hs hv hx hy' hxy _
   ha ha' (L78_m229 hn h hav hr) (by linarith) (by linarith)
 exact fun Z hZ=>⟨(hh Z hZ).1,(hd Z (mem_filter.mp hZ).1).1,(hh Z hZ).2.2⟩
lemma L78_m263 (h:Y.card=b) (hx:X.card≤b) (hne:Y≠X):
   1≤(Y\X).card:=L78_m173 (fun hs=>hne (eq_of_subset_of_card_le hs (hx.trans h.ge)))
lemma L78_m264 (h:X⊆Y):
   (Z∩X).card≤(Z∩Y).card∧pairs X⊆pairs Y:=by
 constructor
 · apply card_le_card
   intro v hv
   obtain ⟨hv,hv'⟩:=mem_inter.mp hv
   exact mem_inter.mpr ⟨hv,h hv'⟩
 intro e he
 obtain ⟨hs,he'⟩:=mem_powersetCard.mp he
 exact mem_powersetCard.mpr ⟨Finset.Subset.trans hs h,he'⟩
lemma L78_m265 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
   (u:Batch n b k y H M K r) (hr:R.card=M)
   {a:ℝ} (ha:0≤a) (ha':a≤powN n (-8/10)) (hav:a*nu M (b-1)≤2*n)
   {A:Fam n} {p:Block n→ℝ}
   (hA:∀ Z∈A,(Z.card=b∧p Z=1)∨(Z∈R.powersetCard (b-1)∧p Z=a))
    (hx:X.card≤b) (hy':Y.card≤b)
   (hxy:(Y∩X).card=2∨X⊆Y):
   (∑ Z∈A,if Z≠X∧Z≠Y∧(2≤(Z∩X).card∨2≤(Z∩Y).card)
     then p Z*fair (pairs Z\(pairs X∪pairs Y)) else 0)≤powN n (-533/1000):=by
 let D:=A.filter fun Z=>Z≠X∧Z≠Y∧(2≤(Z∩X).card∨2≤(Z∩Y).card)
 rw [← sum_filter]
 let V:=if X⊆Y then (∅:Block n) else X
 have hv:V.card≤b:=by unfold V; split; simp; exact hx
 have hv':(V∩Y).card≤2:=by
   unfold V
   split
   · simp
   next he=>rw [inter_comm,hxy.resolve_right he]
 have he:V∪Y=X∪Y∧pairs V∪pairs Y=pairs X∪pairs Y:=by
   unfold V
   split
   next hs=>
     have hh:=(L78_m264 (Z:=X) hs).2
     rw [union_eq_right.mpr hs,union_eq_right.mpr hh]
     simp [pairs]
   exact ⟨rfl,rfl⟩
 rw [← he.2]
 apply L78_m262 (D:=D) (s:=2) (t:=1) (v:=0) hn h hy u hr ha ha' hav hv hy'
   hv' (by omega) (by omega) (by omega) _ (by norm_num) (by norm_num) (by norm_num)
 intro Z hz
 obtain ⟨hz,h₁,h₂,h₃⟩:=mem_filter.mp hz
 rw [he.1]
 constructor
 · rcases h₃ with h₃|h₃
   · exact h₃.trans (L78_m264 subset_union_left).1
   exact h₃.trans (L78_m264 subset_union_right).1
 rcases hA Z hz with ⟨hc,hp⟩|⟨hc,hp⟩
 · refine Or.inl ⟨hc,hp,L78_m263 hc hv ?_,L78_m263 hc hy' h₂⟩
   unfold V
   split
   · intro he
     have hb:=(L78_m42 hn h).1
     rw [he,card_empty] at hc
     omega
   exact h₁
 exact Or.inr ⟨hc,hp,Nat.zero_le _,Nat.zero_le _⟩
lemma L78_m266 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
   (u:Batch n b k y H M K r) (hr:R.card=M)
   {a:ℝ} (ha:0≤a) (ha':a≤powN n (-8/10)) (hav:a*nu M (b-1)≤2*n)
   {A T:Fam n} {p:Block n→ℝ}
   (hA:∀ Z∈A,(Z.card=b∧p Z=1)∨(Z∈R.powersetCard (b-1)∧p Z=a))
   (hT:∀ Z∈T,Z∈R.powersetCard (b-1)∧p Z=a):
   let f (X Y:Block n):=if 2≤(Y∩X).card∧Y≠X then p Y*fair (pairs Y\pairs X) else 0
   let m (X Y:Block n):=if 3≤(Y∩X).card∧¬ X⊆Y then p Y*fair (pairs Y\pairs X) else 0
   (∀ X:Block n,X.card≤b→(∑ Y∈A,f X Y)≤powN n (-533/1000))∧
   (∀ X:Block n,X.card≤b→(∑ Y∈T,f X Y)≤powN n (-796/1000))∧
   (∀ X:Block n,X.card=b-1→(∑ Y∈A,m X Y)≤powN n (-1533/1000)):=by
 intro f m
 have hc:=L78_m56 hn h
 have he:pairs (∅:Block n)=∅:=by simp [pairs]
 constructor
 · intro X hx
   have hb:=L78_m265 hn h hy u hr ha ha' hav hA hx hx (Or.inr (Finset.Subset.refl X))
   simpa [f,and_comm] using hb
 constructor
 · intro X hx
   unfold f
   rw [← sum_filter]
   let D:=T.filter (fun Y=>2≤(Y∩X).card∧Y≠X)
   have he (Y:Block n) (hy:Y∈D):p Y*fair (pairs Y\pairs X)=a*fair (pairs Y\pairs X):=by
     rw [(hT Y (mem_filter.mp hy).1).2]
   rw [sum_congr rfl he]
   exact L78_m230 hn h u hr ha ha' hav hx (by omega:2≤3) (by omega:0≤2)
     (fun Z hz=>⟨(hT Z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.1,
       Nat.zero_le _⟩) (by norm_num) (by norm_num)
 intro X hx
 unfold m
 rw [← sum_filter]
 generalize hD:A.filter (fun Y=>3≤(Y∩X).card∧¬ X⊆Y)=D
 have hi:=L78_m262 (D:=D) (p:=p) (X:=X) (Y:=∅) (z:=-1533/1000)
   (s:=3) (t:=2) (v:=1) hn h hy u hr ha ha' hav (by omega) (by simp) (by simp)
   (by omega) (by omega) (by omega)
   (by
     intro Z hz
     rw [← hD] at hz
     obtain ⟨hz,hi,hne⟩:=mem_filter.mp hz
     rw [union_empty,sdiff_empty]
     have h₁:=L78_m173 hne
     have h₂:=card_sdiff_add_card_inter Z X
     have h₃:=card_sdiff_add_card_inter X Z
     rw [inter_comm] at h₃
     refine ⟨hi,?_⟩
     rcases hA Z hz with ⟨hz,hp⟩|⟨hz,hp⟩
     · exact .inl ⟨hz,hp,by omega,by omega⟩
     have:=(mem_powersetCard.mp hz).2
     exact .inr ⟨hz,hp,by omega,by omega⟩)
   (by norm_num) (by norm_num) (by norm_num)
 simpa only [he,union_empty] using hi
lemma L78_m267 {T J:Fam n} (hs:T⊆J) (a:ℝ)
   (F:Block n→Fam n) (hd:∀ X,Disjoint (F X) J):
   let w (S:Fam n):=a^(S∩J).card/pwr (S\J).card
   let E (X:Block n):=if X∈T then insert X (F X) else F X
   let p (X:Block n):=if X∈T then a else 1
   ∀ X Y:Block n,X≠Y→
   w (E X∪E Y)=p X*p Y*fair (F X∪F Y)∧
   ∀ Z,X≠Z→Y≠Z→w ((E X∪E Y)∪E Z)=
     p X*p Y*p Z*fair ((F X∪F Y)∪F Z):=by
 intro w E p X Y hxy
 let K (V:Block n):Fam n:=if V∈T then {V} else ∅
 have hk (V:Block n):K V⊆J:=by unfold K; split; exact singleton_subset_iff.mpr (hs ‹_›); simp
 have hp (V:Block n):a^(K V).card=p V:=by unfold K p; split <;> simp
 have he (V:Block n):E V=K V∪F V:=by unfold E K; split <;> simp
 have hi {V U:Block n} (hne:V≠U):Disjoint (K V) (K U):=by
   unfold K
   split_ifs <;> simp [hne]
 have hw {A B:Fam n} (hd:Disjoint B J) (hh:A⊆J):
     w (A∪B)=a^A.card*fair B:=L78_m210 J B A a hd hh
 rw [he X,he Y,show K X∪F X∪(K Y∪F Y)=K X∪K Y∪(F X∪F Y) by
   ext e; simp only [mem_union]; tauto]
 have h₀:=disjoint_union_left.mpr ⟨hd X,hd Y⟩
 have h₁:=union_subset (hk X) (hk Y)
 constructor
 · rw [hw h₀ h₁,card_union_of_disjoint (hi hxy),pow_add,hp,hp]
 intro Z hx hy
 rw [he Z,show K X∪K Y∪(F X∪F Y)∪(K Z∪F Z)=
   K X∪K Y∪K Z∪(F X∪F Y∪F Z) by ext e; simp only [mem_union]; tauto]
 rw [hw (disjoint_union_left.mpr ⟨h₀,hd Z⟩) (union_subset h₁ (hk Z)),
   card_union_of_disjoint (disjoint_union_left.mpr ⟨hi hx,hi hy⟩),
   card_union_of_disjoint (hi hxy),pow_add,pow_add,hp,hp,hp]
lemma L78_m268 {S V:Fam n}
   (hs:S⊆insert X (pairs X)) (hv:V⊆insert Y (pairs Y))
   (hx:2<X.card) (hy:2<Y.card) (hne:X≠Y) (h:¬Disjoint S V):
   2≤(X∩Y).card:=by
 obtain ⟨e,he,he'⟩:=not_disjoint_iff.mp h
 by_contra! hi
 rcases mem_insert.mp (hs he) with h₁|h₁ <;>
   rcases mem_insert.mp (hv he') with h₂|h₂
 · exact hne (h₁.symm.trans h₂)
 · have:=(mem_powersetCard.mp h₂).2; subst e; omega
 · have:=(mem_powersetCard.mp h₁).2; subst e; omega
 exact disjoint_left.mp (L78_m234 hi) h₁ h₂
lemma L78_m269 {S V:Fam n}
   (hs:S⊆pairs X) (hv:(pairs Y\V).card≤1):
   fair (S∪V)≤2*fair S*fair (pairs Y\pairs X):=by
 simpa using L78_m226 (Y:=X) (X:=X) (Finset.Subset.trans hs subset_union_left) hv
lemma L78_m270 {S V U:Fam n}
   (hs:S⊆pairs X) (hv:V⊆pairs Y)
   (hv':(pairs Y\V).card≤1) (hu:(pairs Z\U).card≤1):
   fair (S∪V∪U)≤4*fair S*fair (pairs Y\pairs X)*
     fair (pairs Z\(pairs X∪pairs Y)):=by
 apply le_trans (L78_m226 (union_subset_union hs hv) hu)
 apply mul_le_mul_of_nonneg_right _ (L78_m223 _)
 linarith only [L78_m269 hs hv']
lemma L78_m271 (hi:(Z∩Y).card≤2):
   fair (pairs Z\(pairs X∪pairs Y))≤2*fair (pairs Z\pairs X):=by
 apply L78_m225
 have he:(pairs Z∩pairs Y).card≤1:=by
   rw [L78_m158,pairs,card_powersetCard]
   exact (Nat.choose_le_choose 2 hi).trans (Nat.choose_self _).le
 apply le_trans _ he
 apply card_le_card
 simp only [Finset.subset_iff,Finset.mem_sdiff,mem_union,mem_inter]
 tauto
lemma L78_m272 {F:Block n→Fam n}
   (hs:∀ X,F X⊆pairs X) (hx:(pairs X\F X).card≤1)
   (hy:(pairs Y\F Y).card≤1)
   (hi:(X∩Z).card≤2∨X⊆Y):
   fair (F X∪F Y∪F Z)≤8*fair (F Z)*fair (pairs Y\pairs Z)*fair (pairs X\pairs Y):=by
 have hh:fair (pairs X\(pairs Z∪pairs Y))≤2*fair (pairs X\pairs Y):=by
   rcases hi with hi|hi
   · rw [union_comm]
     exact L78_m271 hi
   have he:pairs X⊆pairs Y:=(L78_m264 (Z:=Z) hi).2
   rw [sdiff_eq_empty_iff_subset.mpr he,
     sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans he subset_union_right)]
   unfold fair pwr
   norm_num
 rw [show F X∪F Y∪F Z=F Z∪F Y∪F X by ext; simp only [mem_union]; tauto]
 apply le_trans (L78_m270 (hs Z) (hs Y) hy hx)
 apply le_trans (mul_le_mul_of_nonneg_left hh (by unfold fair pwr; positivity))
 exact le_of_eq (by ring)
lemma L78_m273 {F:Block n→Fam n}
   (hs:∀ X,F X⊆pairs X) (hx:(pairs X\F X).card≤1)
   (hy:(pairs Y\F Y).card≤1)
   (hxy:X≠Y) (hxz:X≠Z) (hyz:Y≠Z)
   (h₁:2≤(Y∩X).card) (h₂:(Y∩X).card=2∨X⊆Y)
   (h₃:2≤(Z∩X).card∨2≤(Z∩Y).card)
   (p:Block n→ℝ) (hp:∀ X,0≤p X):
   let f (X Y:Block n):=if 2≤(Y∩X).card∧Y≠X then p Y*fair (pairs Y\pairs X) else 0
   p X*p Y*fair (F X∪F Y∪F Z)≤
     8*fair (F Z)*(f Z Y*(f Y X+f Z X)+f Z X*f X Y):=by
 intro f
 have hf (U V:Block n):0≤f U V:=by have:=hp V; unfold f fair pwr; split <;> positivity
 have hm:0≤8*fair (F Z):=by unfold fair pwr; positivity
 have hxy':2≤(X∩Y).card:=by rwa [inter_comm]
 by_cases hd:2≤(Y∩Z).card
 · have ha:f Z Y=p Y*fair (pairs Y\pairs Z):=if_pos ⟨hd,hyz⟩
   apply le_trans _ (mul_le_mul_of_nonneg_left
     (le_add_of_nonneg_right (mul_nonneg (hf Z X) (hf X Y))) hm)
   by_cases hi:(X∩Z).card≤2∨X⊆Y
   · apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
       (le_add_of_nonneg_right (hf Z X)) (hf Z Y)) hm)
     rw [ha,show f Y X=p X*fair (pairs X\pairs Y) from if_pos (show 2≤(X∩Y).card∧X≠Y from ⟨hxy',hxy⟩)]
     apply le_trans (mul_le_mul_of_nonneg_left (L78_m272 hs hx hy hi) (mul_nonneg (hp X) (hp Y)))
     exact le_of_eq (by ring)
   apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
     (le_add_of_nonneg_left (hf Y X)) (hf Z Y)) hm)
   have hi':2≤(X∩Z).card:=le_of_lt (lt_of_not_ge (fun h=>hi (.inl h)))
   have h₄:(X∩Y).card≤2:=by rw [inter_comm,h₂.resolve_right (fun h=>hi (.inr h))]
   have hb:=L78_m270 (hs Z) (hs Y) hy hx
   have h₅:=L78_m271 (X:=Z) h₄
   rw [ha,show f Z X=p X*fair (pairs X\pairs Z) from if_pos ⟨hi',hxz⟩,
     show F X∪F Y∪F Z=F Z∪F Y∪F X by ext; simp only [mem_union]; tauto]
   apply le_trans (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h₅
     (by unfold fair pwr; positivity))) (mul_nonneg (hp X) (hp Y)))
   exact le_of_eq (by ring)
 have hd':(Y∩Z).card<2:=lt_of_not_ge hd
 have hz:2≤(X∩Z).card:=by
   rw [inter_comm]
   exact h₃.resolve_right (by rwa [inter_comm])
 apply le_trans _ (mul_le_mul_of_nonneg_left
   (le_add_of_nonneg_left (mul_nonneg (hf Z Y) (add_nonneg (hf Y X) (hf Z X)))) hm)
 rw [show f Z X=p X*fair (pairs X\pairs Z) from if_pos ⟨hz,hxz⟩,
   show f X Y=p Y*fair (pairs Y\pairs X) from if_pos ⟨h₁,hxy.symm⟩,
   union_comm (F X) (F Y)]
 apply le_trans (mul_le_mul_of_nonneg_left (L78_m272 (Z:=Z) hs hy hx (.inl hd'.le))
   (mul_nonneg (hp X) (hp Y)))
 exact le_of_eq (by ring)
lemma L78_m274 (hn:cutoff≤n) (h:Dense n b y)
    {f g:Block n→ℝ} {x yy z:ℝ}
   (ha:(∑ X∈T,f X)≤powN n x)
   (hf:∀ X∈T,0≤f X)
   (hg:∀ X∈T,g X≤powN n yy)
   (hz:1/1000+x+yy≤z):
   (∑ X∈T,8*f X*g X)≤powN n z:=by
 apply L78_m242 hn (x:=x) (y:=1/1000+yy) ha _ (by linarith)
 intro X hX
 rw [mul_comm 8,mul_assoc,← L78_m51 hn]
 apply mul_le_mul_of_nonneg_left _ (hf X hX)
 exact le_trans (mul_le_mul_of_nonneg_left (hg X hX) (by norm_num))
   (mul_le_mul_of_nonneg_right (le_trans (by norm_num) (L78_m113 hn h).2.2.2.2)
     (L78_m47 _ _))
lemma L78_m275 (hn:cutoff≤n) (h:Dense n b y)
   {T A B:Fam n} {f m:Block n→Block n→ℝ} {v s:Block n→ℝ}
   (hf:∀ X Y,0≤f X Y)
   (ha:∀ X:Block n,X.card≤b→(∑ Y∈A,f X Y)≤powN n (-533/1000))
   (ht:∀ X:Block n,X.card≤b→(∑ Y∈T,f X Y)≤powN n (-796/1000))
   (hm:∀ X∈T,(∑ Y∈A,m X Y)≤powN n (-1533/1000))
   (hv:∀ X∈T,0≤v X) (hs:∀ Z∈B,0≤ s Z)
   (hv':(∑ X∈T,v X)≤powN n (1001/1000))
   (hs':(∑ Z∈B,s Z)≤powN n (57/100))
   (hA:∀ X∈A,X.card≤b) (hT:∀ X∈T,X.card≤b) (hB:∀ X∈B,X.card≤b):
   let g (X Y Z:Block n):=8*s Z*(f Z Y*(f Y X+f Z X)+f Z X*f X Y)
   (∑ X∈T,(((∑ Y∈A,8*v X*m X Y)+∑ Z∈B,8*s Z*f Z X) +
     ∑ Y∈A,(8*v X*(f X Y*powN n (-533/1000))+∑ Z∈B,g X Y Z)))≤
     powN n (-6/100):=by
 intro g
 simp only [sum_add_distrib]
 apply L78_m124 hn (x:=-2/10) (y:=-63/1000) _ _ (by norm_num) (by norm_num)
 · apply L78_m124 hn (x:=-5/10) (y:=-22/100) _ _ (by norm_num) (by norm_num)
   · simp_rw [← mul_sum]
     exact L78_m274 hn h hv' hv hm (by norm_num)
   rw [sum_comm]
   simp_rw [← mul_sum]
   exact L78_m274 hn h hs' hs (fun Z hZ=>ht Z (hB Z hZ)) (by norm_num)
 apply L78_m124 hn (x:=-64/1000) (y:=-7/10) _ _ (by norm_num) (by norm_num)
 · simp_rw [← mul_sum]
   apply L78_m274 hn h (yy:=-1066/1000) hv' hv _ (by norm_num)
   intro X hX
   rw [← sum_mul]
   exact L78_m172 hn (ha X (hT X hX)) le_rfl (by norm_num) (L78_m47 _ _)
 have he:(∑ X∈T,∑ Y∈A,∑ Z∈B,g X Y Z)=
     ∑ Z∈B,8*s Z*(∑ X∈T,∑ Y∈A,(f Z Y*(f Y X+f Z X)+f Z X*f X Y)):=by
   simp_rw [sum_comm (s:=A) (t:=B)]
   rw [sum_comm]
   simp only [g,mul_sum]
 rw [he]
 apply L78_m274 hn h (yy:=-13/10) hs' hs _ (by norm_num)
 intro Z hZ
 have hz:=hB Z hZ
 simp only [sum_add_distrib]
 apply L78_m124 hn (x:=-1328/1000) (y:=-1329/1000) _ _ (by norm_num) (by norm_num)
 · rw [sum_comm]
   apply L78_m242 hn (y:=-795/1000) (ha Z hz) _ (by norm_num)
   intro Y hY
   rw [← mul_sum,sum_add_distrib]
   exact mul_le_mul_of_nonneg_left
     (L78_m124 hn (ht Y (hA Y hY)) (ht Z hz) (by norm_num) (by norm_num)) (hf Z Y)
 apply L78_m242 hn (y:=-533/1000) (ht Z hz) _ (by norm_num)
 intro X hX
 rw [← mul_sum]
 exact mul_le_mul_of_nonneg_left (ha X (hT X hX)) (hf Z X)
lemma L78_m276 {α:Type} {S:Finset α} {A B:Fam n} (i:α→Block n)
   (hi:Function.Injective i) (hh:∀ x,i x∈A∨i x∈B)
   {w:α→ℝ} {f g:Block n→ℝ}
   (hf:∀ X,0≤f X) (hg:∀ X,0≤g X)
   (ha:∀ x∈S,i x∈A→w x≤f (i x))
   (hb:∀ x∈S,i x∈B→w x≤g (i x)):
   (∑ x∈S,w x)≤(∑ X∈A,f X)+∑ Y∈B,g Y:=by
 have hl (U:Finset α) (D:Fam n) (v:Block n→ℝ)
     (hv:∀ X,0≤v X) (hu:U⊆S) (hd:∀ x∈U,i x∈D)
     (hw:∀ x∈S,i x∈D→w x≤v (i x)):(∑ x∈U,w x)≤∑ X∈D,v X:=by
   have hs:U.image i⊆D:=by
     intro X hX
     obtain ⟨x,hx,rfl⟩:=mem_image.mp hX
     exact hd x hx
   apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun X _ _=>hv X))
   rw [sum_image hi.injOn]
   exact sum_le_sum fun x hx=>hw x (hu hx) (hd x hx)
 apply L78_m219 (fun x=>i x∈A)
 · exact hl _ _ _ hf (filter_subset _ _) (fun _ h=>(mem_filter.mp h).2) ha
 exact hl _ _ _ hg (filter_subset _ _) (fun x h=>(hh x).resolve_left
   (mem_filter.mp h).2) hb
lemma L78_m277 {B T:Fam n} {g:ℕ→Block n}
   (hg₀:∀ U,U∈B↔∃ j,0≤j∧j<B.card∧g j=U)
   (hg₁:∀ U,U∈T↔∃ j,B.card≤j∧j<B.card+T.card∧g j=U)
   (hd:Disjoint B T):
   (∀ i<B.card+T.card,(i<B.card∧g i∈B)∨(¬ i<B.card∧g i∈T))∧
   (∀ i<B.card+T.card,∀ j<B.card+T.card,g i=g j→i=j):=by
 have hm (i:ℕ) (hi:i<B.card+T.card):
     (i<B.card∧g i∈B)∨(¬ i<B.card∧g i∈T):=by
   by_cases h:i<B.card
   · exact .inl ⟨h,(hg₀ _).mpr ⟨i,Nat.zero_le _,h,rfl⟩⟩
   exact .inr ⟨h,(hg₁ _).mpr ⟨i,by omega,hi,rfl⟩⟩
 refine ⟨hm,?_⟩
 intro i hi j hj he
 rcases hm i hi with ⟨h₁,hi'⟩|⟨h₁,hi'⟩ <;> rcases hm j hj with ⟨h₂,hj'⟩|⟨h₂,hj'⟩
 · exact L78_m253 (g:=g) (L₀:=0) (T:=B) (by simpa using hg₀) h₁ h₂ (by simpa using he)
 · exact (disjoint_left.mp hd hi' (he.symm ▸ hj')).elim
 · exact (disjoint_left.mp hd hj' (he ▸ hi')).elim
 have hh:=L78_m253 (i:=i-B.card) (j:=j-B.card) hg₁ (by omega) (by omega) (by
   rw [Nat.add_sub_of_le (by omega:B.card≤ i),Nat.add_sub_of_le (by omega:B.card≤j),he])
 omega
lemma L78_m278 {F:Block n→Fam n}
   (hs:∀ V,F V⊆pairs V) (hx:(pairs X\F X).card≤1) (hy:(pairs Y\F Y).card≤1)
   {p:Block n→ℝ} (hp:∀ X,0≤p X):
   p X*p Y*fair (F X∪F Y)≤
     8*(p X*fair (pairs X))*(p Y*fair (pairs Y\pairs X)):=by
 apply le_trans (mul_le_mul_of_nonneg_left (L78_m269 (hs X) hy) (mul_nonneg (hp X) (hp Y)))
 have hh:=(L78_m225 hx).trans (show 2*fair (pairs X)≤4*fair (pairs X) by
   linarith [show 0≤fair (pairs X) by unfold fair pwr; positivity])
 have h₁:=hp X
 have h₂:=hp Y
 apply le_trans (mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (L78_m223 _))
   (mul_nonneg h₁ h₂))
 exact le_of_eq (by ring)
lemma L78_m279 {F:Block n→Fam n}
   (hs:∀ V,F V⊆pairs V) (hx:(pairs X\F X).card≤1) (hy:(pairs Y\F Y).card≤1)
   (hz:(pairs Z\F Z).card≤1)
   {p:Block n→ℝ} (hp:∀ X,0≤p X):
   p X*p Y*p Z*fair (F X∪F Y∪F Z)≤
     8*(p X*fair (pairs X))*(p Y*fair (pairs Y\pairs X))*
       (p Z*fair (pairs Z\(pairs X∪pairs Y))):=by
 have hh:=L78_m270 (hs X) (hs Y) hy hz
 have h₁:=hp X
 have h₂:=hp Y
 have h₃:=hp Z
 have h₄:0≤4*p X*p Y*p Z*fair (pairs Y\pairs X)*fair (pairs Z\(pairs X∪pairs Y)):=by
   unfold fair pwr
   positivity
 apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
 linarith only [mul_le_mul_of_nonneg_left (L78_m225 hx) h₄]
lemma L78_m280 {F:Block n→Fam n}
   (hs:∀ V,F V⊆pairs V) (hx:(pairs X\F X).card≤1)
   {p:Block n→ℝ} (hp:∀ X,0≤p X) (hy:p Y=1):
   p X*p Y*fair (F X∪F Y)≤8*fair (F Y)*(p X*fair (pairs X\pairs Y)):=by
 rw [hy,mul_one,union_comm]
 have hh:=mul_le_mul_of_nonneg_left (L78_m269 (hs Y) hx) (hp X)
 linarith only [hh,mul_nonneg (hp X) (show 0≤fair (F X∪F Y) by unfold fair pwr; positivity),
   mul_nonneg (hp X) (show 0≤fair (F Y∪F X) by unfold fair pwr; positivity)]
lemma L78_m281 {c:ℕ} (hc:2<c) (hb:b=c+1)
    (hs:∀ Z∈S,Z.card=b) (ht:∀ Z∈T,Z.card=c)
   (good:Block n→Prop) [DecidablePred good]
   (F:Block n→Fam n) (hf:∀ X,F X⊆pairs X)
   {J:Fam n} (hj:T⊆J) (hd:∀ X,Disjoint (F X) J)
   {a:ℝ} (ha:0≤a)
   (g:ℕ→Block n)
   (hg₀:∀ U,U∈S↔∃ j,0≤j∧j<S.card∧g j=U)
   (hg₁:∀ U,U∈T↔∃ j,S.card≤j∧j<S.card+T.card∧g j=U):
   let A:=S.filter good∪T
   let B:=S.filter fun Y=>¬good Y
   let p (X:Block n):=if X∈T then a else 1
   let w (U:Fam n):=a^(U∩J).card/pwr (U\J).card
   let f (X Y:Block n):=if 2≤(Y∩X).card∧Y≠X then p Y*fair (pairs Y\pairs X) else 0
   let m (X Y:Block n):=if 3≤(Y∩X).card∧¬ X⊆Y then p Y*fair (pairs Y\pairs X) else 0
   let v (X:Block n):=p X*fair (pairs X)
   let s (Z:Block n):=fair (F Z)
   let G (X Y Z:Block n):=8*s Z*(f Z Y*(f Y X+f Z X)+f Z X*f X Y)
   let E (j:ℕ):=if j<S.card then F (g j) else insert (g j) (F (g j))
   let U (j:ℕ):=E (S.card+j)
   let N (j:ℕ):=(univ:Finset (Fin (S.card+j))).filter fun d=>¬ Disjoint (E d.val) (U j)
   let D (j:ℕ):=(N j).filter fun d=>
     let X:=g (S.card+j)
     let Y:=g d.val
     if d.val<S.card then good Y∧((Y∩X).card=2∨X⊆Y)
     else (Y∩X).card=2
   let pairMass (j:ℕ):=∑ d∈N j\D j,w (U j∪E d.val)
   let tripleMass (j:ℕ):=∑ d∈D j,
       ∑ e∈univ with e≠d∧¬ Disjoint (E e.val) (U j∪E d.val),
         w ((U j∪E d.val)∪E e.val)
   (∀ Z∈A,(pairs Z\F Z).card≤1)→
   (∀ X∈T,∀ Y∈A,(Y∩X).card=2∨X⊆Y→
     (∑ Z∈A,if Z≠X∧Z≠Y∧(2≤(Z∩X).card∨2≤(Z∩Y).card)
     then p Z*fair (pairs Z\(pairs X∪pairs Y)) else 0)≤powN n (-533/1000))→
   (∑ j∈range T.card,(pairMass j+tripleMass j))≤
     ∑ X∈T,(((∑ Y∈A,8*v X*m X Y)+∑ Z∈B,8*s Z*f Z X) +
       ∑ Y∈A,(8*v X*(f X Y*powN n (-533/1000))+∑ Z∈B,G X Y Z)):=by
 intro A B p w f m v s G E U N D pairMass tripleMass hA hsum
 let E₀ (X:Block n):=if X∈T then insert X (F X) else F X
 have hd₀:Disjoint S T:=by
   apply disjoint_left.mpr
   intro X hX hY
   have h₁:=hs X hX
   have h₂:=ht X hY
   omega
 have hd₁:Disjoint A B:=by
   apply disjoint_left.mpr
   intro X hX hY
   obtain ⟨hY,hg⟩:=mem_filter.mp hY
   rcases mem_union.mp hX with hh|hh
   · exact hg (mem_filter.mp hh).2
   exact disjoint_left.mp hd₀ hY hh
 have hta:T⊆A:=subset_union_right
 have hB (X:Block n) (hX:X∈B):p X=1:=
   if_neg (disjoint_left.mp hd₀ (mem_filter.mp hX).1)
 have hp (X:Block n):0≤p X:=by unfold p; split <;> linarith
 obtain ⟨hm,hinj⟩:=L78_m277 hg₀ hg₁ hd₀
 have he (i:ℕ) (hi:i<S.card+T.card):E i=E₀ (g i):=by
   unfold E E₀
   rcases hm i hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
   · rw [if_pos h₁,if_neg (disjoint_left.mp hd₀ h₂)]
   rw [if_neg h₁,if_pos h₂]
 have hh (i:ℕ) (hi:i<S.card+T.card):2<(g i).card:=by
   rcases hm i hi with ⟨_,h₂⟩|⟨_,h₂⟩
   · rw [hs _ h₂]; omega
   rw [ht _ h₂]; exact hc
 have he₀ (X:Block n):E₀ X⊆insert X (pairs X):=by
   unfold E₀
   split
   · exact insert_subset_insert X (hf X)
   exact Finset.Subset.trans (hf X) (subset_insert _ _)
 rw [← L78_m133 hg₁ (fun X=>(((∑ Y∈A,8*v X*m X Y)+∑ Z∈B,8*s Z*f Z X) +
       ∑ Y∈A,(8*v X*(f X Y*powN n (-533/1000))+∑ Z∈B,G X Y Z)))]
 apply sum_le_sum
 intro j hjrange
 have hj':=mem_range.mp hjrange
 let X:=g (S.card+j)
 let I:=Fin (S.card+j)
 let i (e:I):=g e.val
 have hX:X∈T:=(hg₁ _).mpr ⟨S.card+j,by omega,by omega,rfl⟩
 have hx:2<X.card:=by rw [ht _ hX]; exact hc
 have hl (e:I):e.val<S.card+T.card:=e.isLt.trans (by omega)
 have hi:Function.Injective i:=fun e d h=>Fin.ext (hinj _ (hl e) _ (hl d) h)
 have hz (e:I):i e∈A∨i e∈B:=by
   rcases hm _ (hl e) with ⟨_,h₂⟩|⟨_,h₂⟩
   · by_cases h:good (i e)
     · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨h₂,h⟩)))
     exact .inr (mem_filter.mpr ⟨h₂,h⟩)
   exact .inl (hta h₂)
 have hne (e:I):X≠i e:=
   fun h=>(Nat.ne_of_lt e.isLt) (hinj _ (hl e) (S.card+j) (by omega) h.symm)
 have hi₀ (e:I):E e.val=E₀ (i e):=he _ (hl e)
 have hu:U j=E₀ X:=he (S.card+j) (by omega)
 have h₀ (e:I) (hd:¬Disjoint (E₀ (i e)) (E₀ X)):2≤(i e∩X).card:=
   L78_m268 (he₀ _) (he₀ _) (hh _ (hl e)) hx (hne e).symm hd
 have h₁ (e d:I) (hen:e≠d) (hd:¬Disjoint (E₀ (i e)) (E₀ (i d))):
     2≤(i e∩i d).card:=L78_m268 (he₀ _) (he₀ _) (hh _ (hl e)) (hh _ (hl d))
       (fun he=>hen (hi he)) hd
 have hD (d:I):d∈D j↔¬Disjoint (E₀ (i d)) (E₀ X)∧i d∈A∧
     ((i d∩X).card=2∨X⊆i d):=by
   simp only [D,N,mem_filter,mem_univ,true_and,hu,hi₀]
   apply and_congr_right
   intro _
   rcases hm _ (hl d) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
   · have ha:i d∈A↔good (g d.val):=by
       rw [show i d=g d.val from rfl]
       simp only [A,mem_union,mem_filter,h₂,true_and,
         disjoint_left.mp hd₀ h₂,or_false]
     rw [if_pos h₁,ha]
   have hn:¬ X⊆i d:=fun hs=>
     hne d (eq_of_subset_of_card_le hs (by rw [ht _ h₂,ht _ hX]))
   rw [if_neg h₁,or_iff_left hn,and_iff_right (hta h₂)]
 unfold pairMass tripleMass N
 simp only [hu,hi₀]
 unfold G v s
 have hw (Y:Block n) (h:X≠Y):
     w (E₀ X∪E₀ Y)=p X*p Y*fair (F X∪F Y)∧
     ∀ Z,X≠Z→Y≠Z→w (E₀ X∪E₀ Y∪E₀ Z)=p X*p Y*p Z*fair (F X∪F Y∪F Z):=
   L78_m267 hj a F hd X Y h
 have ht:=hsum X hX
 have hx:=hA X (hta hX)
 have hs:=hf
 have hd (d:I) (hm:d∈D j):=(hD d).mp hm
 have hd':=fun d h₁ h₂ h₃=>(hD d).mpr ⟨h₁,h₂,h₃⟩
 have hf (X Y:Block n):0≤f X Y:=by have:=hp Y; unfold f fair pwr; split <;> positivity
 have hv:0≤8*(p X*fair (pairs X)):=by have:=hp X; unfold fair pwr; positivity
 apply add_le_add
 · apply L78_m276 i hi hz
   · intro Y
     apply mul_nonneg hv
     have:=hp Y
     unfold m fair pwr
     split <;> positivity
   · exact fun Z=>mul_nonneg (by unfold fair pwr; positivity) (hf Z X)
   · intro d hd₀ ha
     obtain ⟨hn,hn'⟩:=Finset.mem_sdiff.mp hd₀
     have ht:=(mem_filter.mp hn).2
     have ha':=h₀ d ht
     have he:(i d∩X).card≠2:=fun he=>hn' (hd' d ht ha (.inl he))
     change w (E₀ X∪E₀ (i d))≤8*(p X*fair (pairs X))*m X (i d)
     unfold m
     rw [(hw _ (hne d)).1,if_pos (show 3≤(i d∩X).card∧¬ X⊆i d from
       ⟨by omega,fun h=>hn' (hd' d ht ha (.inr h))⟩)]
     exact L78_m278 hs hx (hA _ ha) hp
   intro d hd₀ hb
   have ha':=h₀ d (mem_filter.mp (Finset.mem_sdiff.mp hd₀).1).2
   change w (E₀ X∪E₀ (i d))≤8*fair (F (i d))*f (i d) X
   unfold f
   rw [(hw _ (hne d)).1,if_pos (show 2≤(X∩i d).card∧X≠i d from
     ⟨by rwa [inter_comm],hne d⟩)]
   exact L78_m280 hs hx hp (hB _ hb)
 have he:(∑ _Z∈B,(0:ℝ))=0:=by simp
 apply le_trans _ (le_of_eq (add_zero _))
 rw [← he]
 apply L78_m276 i hi hz
 · intro Y
   apply add_nonneg (mul_nonneg hv (mul_nonneg (hf X Y) (by unfold powN; positivity)))
   exact sum_nonneg fun Z _=>mul_nonneg (by unfold fair pwr; positivity)
     (add_nonneg (mul_nonneg (hf Z Y) (add_nonneg (hf Y X) (hf Z X))) (mul_nonneg (hf Z X) (hf X Y)))
 · exact fun _=>le_rfl
 · intro d hd₀ hy
   obtain ⟨h₂,_,h₃⟩:=hd d hd₀
   let Y:=i d
   have hxy:=hne d
   have ht:=ht _ hy h₃
   have hc (e:I) (he:e∈univ.filter (fun e=>e≠d∧¬Disjoint
       (E₀ (i e)) (E₀ X∪E₀ Y))):
       X≠i e∧Y≠i e∧(2≤(i e∩X).card∨2≤(i e∩Y).card)∧
       w (E₀ X∪E₀ Y∪E₀ (i e))=p X*p Y*p (i e)*fair (F X∪F Y∪F (i e)):=by
     obtain ⟨_,hne',hh'⟩:=mem_filter.mp he
     have hi':i d≠i e:=fun h=>hne' (hi h.symm)
     refine ⟨hne e,hi',?_,(hw _ (hne d)).2 _ (hne e) hi'⟩
     rw [disjoint_union_right] at hh'
     by_cases hd₁:Disjoint (E₀ (i e)) (E₀ X)
     · exact .inr (h₁ e d hne' (fun h=>hh' ⟨hd₁,h⟩))
     exact .inl (h₀ e hd₁)
   have h₁:=h₀ d h₂
   have h₂:=h₃
   let v (Z:Block n):=if Z≠X∧Z≠Y∧(2≤(Z∩X).card∨2≤(Z∩Y).card)
       then p Z*fair (pairs Z\(pairs X∪pairs Y)) else 0
   have hv (Z:Block n):0≤v Z:=by have:=hp Z; unfold v fair pwr; split <;> positivity
   have hf':f X Y=p Y*fair (pairs Y\pairs X):=if_pos ⟨h₁,hxy.symm⟩
   let K:=8*(p X*fair (pairs X))*f X Y
   have hk:0≤K:=mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp X)
     (by unfold fair pwr; positivity))) (hf X Y)
   have hl:(∑ Z∈A,K*v Z)≤8*(p X*fair (pairs X))*(f X Y*powN n (-533/1000)):=by
     rw [← mul_sum,← mul_assoc]
     exact mul_le_mul_of_nonneg_left ht hk
   apply le_trans _ (add_le_add_left hl _)
   apply L78_m276 i hi hz (fun Z=>mul_nonneg hk (hv Z))
   · intro Z
     exact mul_nonneg (by unfold fair pwr; positivity)
       (add_nonneg (mul_nonneg (hf Z Y) (add_nonneg (hf Y X) (hf Z X))) (mul_nonneg (hf Z X) (hf X Y)))
   · intro e he he'
     obtain ⟨hxz,hyz,h₃,hw⟩:=hc e he
     unfold K v
     rw [hw,hf',if_pos ⟨hxz.symm,hyz.symm,h₃⟩]
     exact L78_m279 hs hx (hA _ hy) (hA _ he') hp
   intro e he he'
   obtain ⟨hxz,hyz,h₃,hw⟩:=hc e he
   rw [hw,hB _ he',mul_one]
   exact L78_m273 hs hx (hA _ hy) hxy hxz hyz h₁ h₂ h₃ p hp
 intro d hd₀ hb
 exact (disjoint_left.mp hd₁ (hd d hd₀).2.1 hb).elim
lemma L78_m282 (hn:cutoff≤n) (h:Dense n b y) (hy:y≤46/100)
   (u:Batch n b k y H M K r) (hr:R.card=M)
    (hp:P∈shapes R K (b-1) r) (had:admB b H P)
   {a:ℝ} (ha:0≤a) (ha':a≤powN n (-8/10)) (hav:a*nu M (b-1)≤2*n):
     let c:=b-1
     let W:=inside P\inside H
     let Q:=a*centerB b H R+(a*nu M c*d c/d M)^2*d M/2
     let F (U:Block n):=pairs U\(W∪inside H)
     let J:=clean c H R
     let w (S:Fam n):=a^(S∩J).card/pwr (S\J).card
     let coreMarks:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
     let L₀:=(tests b H).card
     let m:=coreMarks.card
     ∀ g:ℕ→Block n,
     (∀ U,U∈tests b H↔∃ j,0≤j∧j<L₀∧g j=U)→
     (∀ U,U∈coreMarks↔∃ j,L₀≤j∧j<L₀+m∧g j=U)→
     let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
     let U (j:ℕ):=E (L₀+j)
     let N' (j:ℕ):=(univ:Finset (Fin (L₀+j))).filter
       fun v=>¬ Disjoint (E v.val) (U j)
     let D (j:ℕ):=(N' j).filter fun d=>
       let Z:=g (L₀+j)
       let Y:=g d.val
       if d.val<L₀ then Y∈ordinary b H∧Disjoint (pairs Y) W∧
         ((Y∩Z).card=2∨Z⊆Y)
       else (Y∩Z).card=2
     let pairMass (j:ℕ):=∑ d∈N' j\D j,w (U j∪E d.val)
     let tripleMass (j:ℕ):=∑ d∈D j,
       ∑ e∈univ with e≠d∧¬ Disjoint (E e.val) (U j∪E d.val),
         w ((U j∪E d.val)∪E e.val)
     let cov (j:ℕ):=∑ d∈D j,
       (w (U j∪E d.val) - w (U j)*w (E d.val))
     |(∑ j∈range m,cov j) - Q|≤powN n (-6/100)∧
     (∑ j∈range m,(pairMass j+tripleMass j))≤powN n (-6/100):=by
 intro c W Q F J w T L₀ m g hg₀ hg₁ E U N D pairMass tripleMass cov
 have hc:2<c:=L78_m56 hn h
 have hd (X:Block n):Disjoint (F X) J:=L78_m211 H W hc
 constructor
 ·
   let I:=R.powersetCard c
   let O:=ordinary b H
   let f (X Y:Block n):=if X∈T∧Disjoint (pairs Y) W∧((Y∩X).card=2∨X⊆Y)
       then a*(fair (F X∪F Y) - fair (F X)*fair (F Y)) else 0
   let G (X Y:Block n):=if X∈T∧Y∈T∧(Y∩X).card=2
       then a*a*(fair (F X∪F Y) - fair (F X)*fair (F Y)) else 0
   let A (X Y:Block n):=if Y∈O then f X Y else 0
   have ht:T⊆J:=filter_subset _ _
   have hi:T⊆I:=Finset.Subset.trans ht (filter_subset _ _)
   have he (j:ℕ) (hj:j< m):g (L₀+j)∈T:=
     (hg₁ _).mpr ⟨L₀+j,by omega,by omega,rfl⟩
   have hh:(∑ j∈range m,cov j)=
       (∑ X∈T,∑ Y∈tests b H,A X Y)+(∑ X∈T,∑ Y∈T,G X Y)/2:=by
     apply L78_m257 hg₀ hg₁
     · intro X hX Y hY
       simp only [G,hX,hY,true_and,inter_comm Y X,union_comm (F Y) (F X),
         mul_comm (fair (F Y)) (fair (F X))]
     · intro X hX
       have ht':=(mem_powersetCard.mp (hi hX)).2
       simp [G,show X.card≠2 by omega]
     intro j hj
     let X:=g (L₀+j)
     have hX:X∈T:=he j hj
     let sel (i:ℕ):=if i<L₀ then g i∈ordinary b H∧Disjoint (pairs (g i)) W∧
         ((g i∩X).card=2∨X⊆g i) else (g i∩X).card=2
     let v (i:ℕ):=if sel i then w (U j∪E i) - w (U j)*w (E i) else 0
     refine ⟨v,?_,?_,?_⟩
     · unfold cov D N
       rw [filter_filter,sum_filter]
       apply sum_congr rfl
       intro i _
       exact L78_m255 J a (U j) (E i.val) (sel i.val)
     · intro i hi'
       have hw:w (U j∪E i) - w (U j)*w (E i)=
           a*(fair (F X∪F (g i))-fair (F X)*fair (F (g i))):=by
         unfold U E
         rw [if_pos hi',if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ j))]
         exact (L78_m256 (a:=a) (hd X) (hd (g i)) (ht hX)).1
       change v i=A X (g i)
       simp only [v,sel,hw,A,O,f,hX,true_and]
       split_ifs <;> first | rfl | tauto
     intro i hi'
     have hY:=he i (lt_trans hi' hj)
     have hne:X≠g (L₀+i):=fun e=>
       (Nat.ne_of_lt hi') (L78_m253 hg₁ (lt_trans hi' hj) hj e.symm)
     have hw:w (U j∪E (L₀+i)) - w (U j)*w (E (L₀+i))=
         a*a*(fair (F X∪F (g (L₀+i)))-fair (F X)*fair (F (g (L₀+i)))):=by
       unfold U E
       rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ i)),if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ j))]
       exact (L78_m256 (a:=a) (hd X) (hd (g (L₀+i))) (ht hX)).2 _ (ht hY) hne
     change v (L₀+i)=G X (g (L₀+i))
     simp only [v,sel,if_neg (Nat.not_lt.mpr (Nat.le_add_right L₀ i)),hw,G,hX,hY,true_and]
   have ha₁:(∑ X∈T,∑ Y∈tests b H,A X Y)=∑ X∈J,∑ Y∈O,f X Y:=by
     have h₁:(tests b H).filter (fun Y=>Y∈O)=O:=by
       ext Y
       exact mem_filter.trans ⟨fun h=>h.2,fun h=>⟨(Finset.mem_sdiff.mp h).1,h⟩⟩
     simp only [A,← sum_filter,h₁]
     apply L78_m258 ht
     intro X _ h'
     simp [f,h']
   have ha₂:(∑ X∈T,∑ Y∈T,G X Y)=∑ X∈I,∑ Y∈I,G X Y:=by
     apply Eq.trans (b:=∑ X∈T,∑ Y∈I,G X Y)
     · exact sum_congr rfl (fun X _=>L78_m258 hi (fun Y _ h'=>by simp [G,h']))
     exact L78_m258 hi (fun X _ h'=>by simp [G,h'])
   have hw (e:Block n) (he:e∈W):e.card=2:=by
     obtain ⟨_,_,h'⟩:=mem_biUnion.mp (Finset.mem_sdiff.mp he).1
     exact (mem_powersetCard.mp h').2
   have h₁:|(∑ X∈J,∑ Y∈O,f X Y) - a*centerB b H R|≤powN n (-3/10):=
     L78_m245 hn h hy u hr ha ha' hav (L78_m68 hn h u hp).1 hw
   have h₂:|(∑ X∈I,∑ Y∈I,G X Y) - (a*nu M c*d c/d M)^2*d M|≤powN n (-3/10):=
     L78_m251 hn h u hr hp ha hav
   rw [hh,ha₁,ha₂]
   unfold Q
   have h₃:=L78_m123 hn (x:=-3/10) (y:=-3/10) (z:=-6/100) (by norm_num) (by norm_num)
   rw [abs_le] at h₁ h₂ ⊢
   constructor <;> linarith only [h₁,h₂,h₃]
 let S:=tests b H
 let good (Y:Block n):=Y∈ordinary b H∧Disjoint (pairs Y) W
 let A:=S.filter good∪T
 let B:=S.filter (fun Y=>¬good Y)
 let p (X:Block n):=if X∈T then a else 1
 let f (X Y:Block n):=if 2≤(Y∩X).card∧Y≠X then p Y*fair (pairs Y\pairs X) else 0
 let m' (X Y:Block n):=if 3≤(Y∩X).card∧¬ X⊆Y then p Y*fair (pairs Y\pairs X) else 0
 let v (X:Block n):=p X*fair (pairs X)
 let s (Z:Block n):=fair (F Z)
 let G (X Y Z:Block n):=8*s Z*(f Z Y*(f Y X+f Z X)+f Z X*f X Y)
 have hb:b=c+1:=by unfold c at hc ⊢; omega
 have hs (Z:Block n) (hZ:Z∈S):Z.card=b:=
   (mem_powersetCard.mp (Finset.mem_sdiff.mp hZ).1).2
 have hj:T⊆J:=filter_subset _ _
 have hti:T⊆R.powersetCard (b-1):=Finset.Subset.trans hj (filter_subset _ _)
 have ht (Z:Block n) (hZ:Z∈T):Z.card=c:=(mem_powersetCard.mp (hti hZ)).2
 have htc (Z:Block n) (hZ:Z∈T):Z.card≤b:=(ht Z hZ).le.trans (Nat.sub_le _ _)
 have hbc (Z:Block n) (hZ:Z∈B):Z.card≤b:=(hs Z (mem_filter.mp hZ).1).le
 have hac (Z:Block n) (hZ:Z∈A):Z.card≤b:=by
   rcases mem_union.mp hZ with h₁|h₁
   · exact (hs Z (mem_filter.mp h₁).1).le
   exact htc Z h₁
 have hT (Z:Block n) (hZ:Z∈T):Z∈R.powersetCard (b-1)∧p Z=a:=
   ⟨hti hZ,if_pos hZ⟩
 have hA (Z:Block n) (hZ:Z∈A):
     (Z.card=b∧p Z=1)∨(Z∈R.powersetCard (b-1)∧p Z=a):=by
   rcases mem_union.mp hZ with h₁|h₁
   · have he:=hs Z (mem_filter.mp h₁).1
     exact .inl ⟨he,if_neg (fun h'=>by have:=ht Z h'; omega)⟩
   exact .inr (hT Z h₁)
 have hF (X:Block n):F X⊆pairs X:=fun _ h=>(Finset.mem_sdiff.mp h).1
 have hF' (Z:Block n) (hZ:Z∈A):(pairs Z\F Z).card≤1:=by
   rcases mem_union.mp hZ with h₁|h₁
   · obtain ⟨_,ho,h₁⟩:=mem_filter.mp h₁
     exact (L78_m187 ho h₁).2
   exact L78_m240 (hj h₁) (mem_filter.mp h₁).2.2
 have hsum (X:Block n) (hx:X∈T) (Y:Block n) (hY:Y∈A)
     (hxy:(Y∩X).card=2∨X⊆Y):
     (∑ Z∈A,if Z≠X∧Z≠Y∧(2≤(Z∩X).card∨2≤(Z∩Y).card)
     then p Z*fair (pairs Z\(pairs X∪pairs Y)) else 0)≤powN n (-533/1000):=
   L78_m265 hn h hy u hr ha ha' hav hA (htc X hx) (hac Y hY) hxy
 obtain ⟨h₁,h₂,h₃⟩:=L78_m266 hn h hy u hr ha ha' hav hA hT
 have h₄ (X:Block n) (hX:X∈T):
     (∑ Y∈A,m' X Y)≤powN n (-1533/1000):=h₃ X (ht X hX)
 have hp₀ (X:Block n):0≤p X:=by unfold p; split; exact ha; norm_num
 have hf (X Y:Block n):0≤f X Y:=by have:=hp₀ Y; unfold f fair pwr; split <;> positivity
 have hv (X:Block n) (_:X∈T):0≤v X:=
   mul_nonneg (hp₀ X) (L78_m223 _)
 have hv':(∑ X∈T,v X)≤powN n (1001/1000):=by
   have he (X:Block n) (hX:X∈T):v X=a*fair (pairs X):=by unfold v; rw [(hT X hX).2]
   rw [sum_congr rfl he]
   exact (L78_m232 ha hti).trans (L78_m229 hn h hav hr)
 have hs':(∑ Z∈B,s Z)≤powN n (57/100):=L78_m261 hn h hy u hp had
 have hu:=L78_m275 hn h hf h₁ h₂ h₄ hv (fun _ _=>by unfold s fair pwr; positivity)
   hv' hs' hac htc hbc
 have hl:=L78_m281 hc hb hs ht good F hF hj hd ha g hg₀ hg₁ hF' hsum
 apply le_trans _ hu
 have hD (j:ℕ):D j=(N j).filter (fun d=>
     let X:=g (L₀+j)
     let Y:=g d.val
     if d.val<L₀ then good Y∧((Y∩X).card=2∨X⊆Y)
     else (Y∩X).card=2):=by
   ext d
   simp only [D,mem_filter,good,and_assoc]
 unfold pairMass tripleMass
 simp only [hD]
 exact hl
end
theorem L78 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (ht : bitTilt b H) (ha : Normal b H M K r)
    (hf : Forcing b H M K r) (loss : BitLoss) : Singles b k y H M K r := by
  let N:=d M
  let c:=b-1
  let V:=nu M c
  let B:ℝ:=r c
  let q:=if y≤46/100 then B/V else 0
  let t:=q*V*d c/N
  apply L78_m70 hn h hm u ht ha hf
  intro hq i hi l hl R W z x a p A w Z
  obtain ⟨hM,hP,had⟩:=L78_m34 hi
  have hx:|x|≤L n^6/n:=(L78_m69 hn h hm u i hi l hl).2.1
  have hr:0<ratioAvoid b H W p:=
    (L78_m33 hf ⟨had,R,hM,hP⟩ R hx).1
  have hp:∀ e,0<p e∧p e<1:=fun _=>L78_m94 _
  have ha':=L78_m101 hn h hm u hP had l hl
  let S:=a*A - a^2*V/2+z*t*((W.card:ℝ)+x*N/2)
  let Q:=a*centerB b H R+(z*t)^2*N/2
  let F (U:Block n):=pairs U\(W∪inside H)
  let J:=clean c H R
  have hsmall:a≤1/2:=ha'.2.1.trans (L78_m108 hn h).2.2.2.1
  let coreMarks:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧(pairs U∩W).card≤1)
  let tail:=J.filter (fun U=>¬ pairs U⊆W∪inside H∧1<(pairs U∩W).card)
  let L₀:=(tests b H).card
  let m:=coreMarks.card
  let k₀:=tail.card
  let b₀:=(J.filter (fun U=>pairs U⊆W∪inside H)).card
  obtain ⟨hb,g,h₀,h₁,h₂,h₃,h₄,h₅⟩:=L78_m106 (c:=c) H W R b
  let E (j:ℕ):=if j<L₀ then F (g j) else insert (g j) (F (g j))
  let N' (j:ℕ):=(Finset.univ:Finset (Fin (L₀+j))).filter
    fun v=>¬ Disjoint (E v.val) (E (L₀+j))
  let D (j:ℕ):=(N' j).filter fun d=>
    let Z:=g (L₀+j)
    let Y:=g d.val
    if d.val<L₀ then Y∈ordinary b H∧Disjoint (pairs Y) W∧
      ((Y∩Z).card=2∨Z⊆Y)
    else (Y∩Z).card=2
  obtain ⟨hbase,hall,hne,hs,hu,hd⟩:=L78_m104 b c (L78_m56 hn h)
    H W R p hp hr a ha'.1 hsmall L₀ m k₀ b₀ g h₀ h₁ h₄ h₅
  have hD (j:ℕ) (_:j< m) (d:Fin (L₀+j)) (hd:d∈D j):
      ¬ Disjoint (E d.val) (E (L₀+j)):=by
    have h':D j⊆N' j:=by unfold D; apply Finset.filter_subset
    have hh:=h' hd
    simp only [N',Finset.mem_filter,Finset.mem_univ,true_and] at hh
    exact hh
  have hb':|a*((b₀:ℝ)-B)|≤eps n/100:=by
    rw [hb]
    exact ha'.2.2
  have hc:=L78_m56 hn h
  let C (X:Fam n):=∀ V∈tests b H,¬ F V⊆X
  let p' (e:Block n):=if e∈J then 1-Real.exp (-a)
      else if e∈pairs (Finset.univ:Block n) then p e else 0
  let U (j:ℕ):=E (L₀+j)
  let P (j:ℕ):=allOn p' (U j)
  have hpre:C=avoids (fun j:Fin L₀=>E j.val):=
    funext fun X=>propext (hbase X)
  have hfull:(fun X=>C X∧∀ j∈J,¬ insert j (F j)⊆X)=
      avoids (fun j:Fin (L₀+m+k₀+b₀)=>E j.val):=funext fun X=>propext (hall X)
  have hpos:0<probBits p' (avoids (fun j:Fin L₀=>E j.val)):=by
    have hac:probBits p' C=avoidMass b H W p:=by
      have he:(fun X:Fam n=>∀ V∈tests b H,
          ¬ free H V⊆(X∩pairs (Finset.univ:Block n)∪W))=C:=by
        funext X
        simp only [L78_m84,C,F]
      rw [← he]
      exact L78_m82 b c hc H W R p a
    rw [← hpre,hac]
    exact (L78_m92 p hp b H W hr).1
  have htq:∀ e,0≤p' e∧p' e<1:=L78_m93 p hp _ _ ha'.1
  suffices res:∃ δ:ℝ,|δ|≤eps n/20∧
      probBits p' (avoids (fun j:Fin (L₀+m+k₀+b₀)=>E j.val)) /
        probBits p' (avoids (fun j:Fin L₀=>E j.val))=Real.exp (-a*B-S+Q+δ) by
    obtain ⟨δ,hδ,hj⟩:=res
    refine ⟨δ,hδ,(L78_m85 b c hc H W R p a).trans ?_⟩
    change probBits p' (fun X=>C X∧∀ j∈J,¬ insert j (F j)⊆X)/probBits p' C=_
    rw [hfull,hpre,hj]
    congr 1
    unfold S Q
    ring
  obtain ⟨ha₀,ha₁,_⟩:=ha'
  have hav:=L78_m144 hn h hm u l hl
  let pairMass (j:ℕ):=∑ d∈N' j\D j,allOn p' (U j∪E d.val)
  let tripleMass (j:ℕ):=∑ d∈D j,
    ∑ e∈Finset.univ with e≠d∧¬ Disjoint (E e.val) (U j∪E d.val),
      allOn p' ((U j∪E d.val)∪E e.val)
  let cov (j:ℕ):=∑ d∈D j,
    (allOn p' (U j∪E d.val) - allOn p' (U j)*allOn p' (E d.val))
  have hcount:
      |(∑ j∈Finset.range m,cov j) - Q|≤eps n/100∧
      (∑ j∈Finset.range m,(pairMass j+tripleMass j))≤powN n (-5/100):=by
    have hy:y≤46/100:=by
      by_contra he
      exact hq (if_neg he)
    obtain ⟨hcov,hm₀⟩:=L78_m282 hn h hy u hM hP had ha₀ ha₁ hav g h₀ h₂
    have hx₀:|x|≤powN n (-8/10):=(L78_m141 hn h u hP hx).1.trans
      (L78_m107 hn).2.2.1.le
    let q' (e:Block n):=if e∈J then a
      else if e∈pairs (Finset.univ:Block n) then (1:ℝ)/2 else 0
    let w (S:Fam n):=a^(S∩J).card/pwr (S\J).card
    let selected (j:ℕ):=∑ d∈D j,w (U j∪E d.val)
    let cov₀ (j:ℕ):=∑ d∈D j,(w (U j∪E d.val) - w (U j)*w (E d.val))
    let pair₀ (j:ℕ):=∑ d∈N' j\D j,w (U j∪E d.val)
    let triple₀ (j:ℕ):=∑ d∈D j,
      ∑ e∈Finset.univ with e≠d∧¬ Disjoint (E e.val) (U j∪E d.val),
        w ((U j∪E d.val)∪E e.val)
    have hc₀:|(∑ j∈Finset.range m,cov₀ j) - Q|≤powN n (-6/100):=by
      have he:Q=a*centerB b H R+(a*nu M c*d c/d M)^2*d M/2:=by
        unfold Q a
        ring
      rw [he]
      exact hcov
    have hs₀:(∑ j∈Finset.range m,selected j)≤powN n (6/10):=by
      have ha':a≤1/2:=ha₁.trans (L78_m108 hn h).2.2.2.1
      let p (e:Block n):=if e∈J then a else (1:ℝ)/2
      have hp (e:Block n):0≤p e∧p e<1:=by
        unfold p
        split
        · exact ⟨ha₀,lt_of_le_of_lt ha' (by norm_num)⟩
        · norm_num
      have hu (e:Block n):p e≤2/3:=by
        unfold p
        split
        · exact ha'.trans (by norm_num)
        · norm_num
      have hw (S:Fam n):allOn p S=w S:=L78_m200 J S a
      have ht':(∑ j∈Finset.range m,triple₀ j)≤powN n (-6/100):=by
        apply le_trans _ (show (∑ j∈Finset.range m,(pair₀ j+triple₀ j))≤
          powN n (-6/100) from hm₀)
        apply Finset.sum_le_sum
        intro j _
        have hP':0≤pair₀ j:=by
          apply Finset.sum_nonneg
          intro d _
          rw [← hw]
          exact Finset.prod_nonneg fun _ _=>(hp _).1
        linarith only [hP']
      have hU:(∑ j∈Finset.range m,allOn p (U j))≤4*n:=
        L78_m213 hn h hM H i.2 ha₀ hav L₀ g h₂
      apply L78_m209 hn m selected triple₀ (fun j=>allOn p (U j)) _ ht' hU
      intro j hj
      have hd (d:Fin (L₀+j)) (h':d∈D j):¬ Disjoint (E d.val) (U j):=by
        have hh:=h'
        simp only [D,N',Finset.mem_filter,Finset.mem_univ,true_and] at hh
        exact hh.1
      have hres (d:Fin (L₀+j)) (h':d∈D j):
          (allOn p (E d.val\U j))^2≤powN n (-18/10):=by
        have hh:=h'
        simp only [D,Finset.mem_filter] at hh
        exact L78_m188 hn h H W R p hp hu L₀ g h₂ j hj d hh.2
      have he:=L78_m208 hn hp (fun v:Fin (L₀+j)=>E v.val) (U j) (D j) hd hres
      simp only [hw] at he
      rw [hw]
      exact he
    let d₀:=b.choose 2+1
    let η:=powN n (-7/10)
    have hw (S:Fam n) (hs:∀ e∈S,e∈J∨e.card=2):
        allOn q' S=a^(S∩J).card/pwr (S\J).card:=L78_m201 J S a hs
    have he (v:ℕ) (hv:v<L₀+m):(E v).card≤d₀∧
        ∀ e∈E v,e∈J∨e.card=2:=L78_m202 (R:=R) (H:=H) (W:=W) b L₀ g h₀ h₂ v hv
    have hv (j:ℕ) (hj:j< m) (d:Fin (L₀+j)):(E d.val).card≤d₀∧
        ∀ e∈E d.val,e∈J∨e.card=2:=he d.val (by omega)
    have hu (j:ℕ) (hj:j< m):(U j).card≤d₀∧
        ∀ e∈U j,e∈J∨e.card=2:=he (L₀+j) (by omega)
    obtain ⟨hη,hη',_,_,_⟩:=L78_m108 hn h
    obtain ⟨hq',hp'⟩:=L78_m198 hn h H R ha₀ ha₁ hx₀
    constructor
    · apply L78_m204 hn (B:=∑ j∈Finset.range m,cov₀ j)
        (S:=∑ j∈Finset.range m,selected j) _ hc₀ hs₀
      apply L78_m203 (I:=Finset.range m) cov cov₀ selected (4*η)
      intro j hj
      have hj':=Finset.mem_range.mp hj
      apply L78_m203 (I:=D j) (fun d:Fin (L₀+j)=>
        allOn p' (U j∪E d.val) - allOn p' (U j)*allOn p' (E d.val))
        (fun d=>w (U j∪E d.val) - w (U j)*w (E d.val))
        (fun d=>w (U j∪E d.val)) (4*η)
      intro d _
      exact L78_m205 J a p' q' hη hη' hq' hp' hw (U j) (E d.val) (hu j hj') (hv j hj' d)
    apply le_trans _ (L78_m199 hn).2
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show (∑ j∈Finset.range m,(pair₀ j+triple₀ j))≤powN n (-6/100) from hm₀)
      zero_le_two)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj':=Finset.mem_range.mp hj
    have hj₁:=(hu j hj').1
    have hj₂:=(hu j hj').2
    have hh (d:Fin (L₀+j)):(U j∪E d.val).card≤2*d₀∧
        ∀ e∈U j∪E d.val,e∈J∨e.card=2:=by
      obtain ⟨hd,hd'⟩:=hv j hj' d
      exact ⟨(Finset.card_union_le _ _).trans (by omega),
        fun e he=>(Finset.mem_union.mp he).elim (hj₂ e) (hd' e)⟩
    rw [mul_add]
    apply add_le_add
    · unfold pairMass pair₀
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d _
      obtain ⟨hd,hd'⟩:=hh d
      exact L78_m206 J a p' q' hη' hq' hp' hw _ (hd.trans (by unfold d₀; omega)) hd'
    unfold tripleMass triple₀
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨hd,hd'⟩:=hh d
    obtain ⟨he₁,he₂⟩:=hv j hj' v
    have hs:((U j∪E d.val)∪E v.val).card≤3*d₀:=
      (Finset.card_union_le _ _).trans (by omega)
    exact L78_m206 J a p' q' hη' hq' hp' hw _ hs
      (fun e he=>(Finset.mem_union.mp he).elim (hd' e) (he₂ e))
  obtain ⟨h₁',h₂'⟩:=hcount
  refine L78_m97 loss (Block n) p' htq L₀ m k₀ b₀ E D hne hD hpos hs a hu hd
    B S Q (eps n) hb' ?_ h₁' ?_ ?tailBound
  ·
    have hN:0<N:=(L78_m55 hn u).2
    have he:S=a*A - a^2*V/2+a*V*((W.card:ℝ)*d c/N+d c*x/2):=by
      have halg (z q V d N w x:ℝ) (hn':0<N):
          z*(q*V*d/N)*(w+x*N/2)=(z*q)*V*(w*d/N+d*x/2):=by
        field_simp
      exact congrArg (fun y=>a*A - a^2*V/2+y) (halg z q V (d c) N W.card x hN)
    rw [he]
    exact L78_m143 hn h u hP hM hx ha₀ ha₁ hav L₀ g h₂
  case tailBound=>
    have h₃':=L78_m147 hn h u hP hx ha₀ L₀ m g h₃
    have h₄:=L78_m176 hn h u hP hM
    have h₅:=L78_m148 hn ha₁ hav
    apply le_trans _ h₅
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply h₃'.trans
    exact mul_le_mul_of_nonneg_left h₄ (mul_nonneg (by norm_num) ha₀)
  have ht':=(L78_m107 hn).2.2.2.1
  have hx':|x|≤1/2:=(L78_m141 hn h u hP hx).1.trans ht'
  have ha':a≤1/2:=ha₁.trans ((L78_m107 hn).2.2.1.symm.le.trans ht')
  obtain ⟨hp,hu⟩:=L78_m183 H R c hx' ha₀ ha'
  obtain ⟨hz,hs⟩:=L78_m191 hn h u hP hM hx ha₀ ha' hav L₀ g h₂
  apply L78_m194 hn (P:=P) (S:=fun j=>pairMass j+tripleMass j) _ hs h₂'
  intro j hj
  have hd (d:Fin (L₀+j)) (h':d∈D j):¬ Disjoint (E d.val) (U j):=by
    have hh:=h'
    simp only [D,N',Finset.mem_filter,Finset.mem_univ,true_and] at hh
    exact hh.1
  have hres (d:Fin (L₀+j)) (h':d∈D j):
      (allOn p' (E d.val\U j))^2≤powN n (-18/10):=by
    have hh:=h'
    simp only [D,Finset.mem_filter] at hh
    exact L78_m188 hn h H W R p' hp hu L₀ g h₂ j hj d hh.2
  exact L78_m193 hp (fun v:Fin (L₀+j)=>E v.val) (U j) (D j) (N' j\D j)
    (show 0≤powN n (-18/10) by unfold powN; positivity) hd hres (hz j hj)
theorem L79_aux1 (hn : cutoff ≤ n) :
    Real.exp (powN n (19/100)) / Real.exp (powN n (1/5)) ≤ eps n / 2 := by
  let x := powN n (1/1000)
  have hx : 1000000000 ≤ x := (L78_aux9 hn).1
  have hn1 := (L78_aux8 hn).1
  have hg : x ≤ powN n (19/100) :=
    Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
  have he : 200000 * x ≤ powN n (1/5) - powN n (19/100) := by
    have h1 : x * powN n (19/100) ≤ powN n (1/5) := by
      unfold x powN
      rw [← Real.rpow_add (by linarith only [hn1] : (0:ℝ) < n)]
      exact Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
    linarith only [h1,hg,hx,mul_le_mul_of_nonneg_right
      (show 200001 ≤ x by linarith only [hx]) (show 0 ≤ powN n (19/100) by linarith only [hg,hx])]
  have hd : 200000 * x ≤ Real.exp (powN n (1/5) - powN n (19/100)) :=
    le_trans (by linarith only [he]) (Real.add_one_le_exp _)
  rw [← Real.exp_sub, ← neg_sub, Real.exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le (by linarith only [hx]) hd).trans ?_
  calc
    _ = 1 / (100000*x) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (L78_aux10 hn) (by norm_num)
theorem L79_aux2 {α : Type} (s : Finset α) (f g t : α → ℝ)
    (a C B e : ℝ) (ha : 0 ≤ a) (hc : 0 < C) (he : B/C ≤ e/2)
    (hp : ∀ x, f x ≤ t x + g x / C)
    (h1 : |av s f - a| ≤ e/2 * a) (h2 : av s g ≤ B * a) :
    (1-e)*a ≤ av s t := by
  have hf : av s f ≤ av s t + av s g / C := by
    rw [← L78_aux3]
    unfold av
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hp x) (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hc.le
  have h4 := mul_le_mul_of_nonneg_right he ha
  rw [div_mul_eq_mul_div] at h4
  linarith only [hf, h3, h4, (abs_le.mp h1).1]
theorem L79_aux3 (x C z : ℝ) (hc : 0 < C) (hz : 0 < z) :
    x ^ 1 / z ≤ min x C / z + x ^ 2 / z / C := by
  rw [pow_one, show x^2 / z / C = x^2 / C / z by ring, ← add_div]
  apply div_le_div_of_nonneg_right _ hz.le
  by_cases hx : x ≤ C
  · rw [min_eq_left hx]
    linarith [div_nonneg (sq_nonneg x) hc.le]
  rw [min_eq_right (le_of_not_ge hx)]
  have h1 : x ≤ x^2 / C := by
    rw [le_div_iff₀ hc, sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith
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
theorem L79 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r)
    (ha : Normal b H M K r) (ht : Singles b k y H M K r) :
    (denseTrial b k y H M K r).First (fibers b H) := by
  intro i hi
  have hz := (ha _ (L79_aux5 hi).2.1).1
  obtain ⟨h1,h2⟩ := ht i hi
  refine L79_aux2 _ _ _ _ _ _ _ _ ?_ (Real.exp_pos _) (L79_aux1 hn) ?_ h1 h2
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (L79_aux4 _ _ _)) hz.le
  intro G
  by_cases hp : proper G i.2
  · simp only [plainTerm, denseTrial, if_pos hp]
    exact L79_aux3 _ _ _ (Real.exp_pos _) hz
  · simp only [plainTerm, denseTrial, if_neg hp, zero_div, add_zero, le_refl]
theorem L80_aux1 (ha : Normal b H M K r) {i : Item n}
    (hi : i ∈ (denseTrial b k y H M K r).C) (G : Graph n) :
    0 ≤ (denseTrial b k y H M K r).term i G ∧
    (denseTrial b k y H M K r).term i G ≤ plainTerm b y H M K r i G 1 := by
  have hz := (ha _ (L79_aux5 hi).2.1).1
  by_cases hp : proper G i.2
  · simp only [plainTerm, denseTrial, if_pos hp, pow_one]
    exact ⟨div_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le) hz.le,
      div_le_div_of_nonneg_right (min_le_left _ _) hz.le⟩
  simp only [plainTerm, denseTrial, if_neg hp, le_refl, and_self]
theorem L81_aux1 (u : Batch n b k y H M K r) (hn : cutoff ≤ n)
    (h : Dense n b y) (ha : Normal b H M K r)
    {P : Fam n} (hp : P ∈ retained b k y H M K) :
    Real.exp (-powN n (1/10)) ≤ normalizer b H K r (leftV P) := by
  have hh := hp
  simp only [retained,chosen,Finset.mem_filter] at hh
  obtain ⟨hz,hl⟩ := ha _ hh.2.1
  have hg := hh.1.2.1
  apply (Real.le_log_iff_exp_le hz).mp
  refine le_trans ?_ hl
  have hm := mul_le_mul_of_nonneg_left hg
    (div_nonneg (L78_aux17 hn h u).1 (L78_aux18 hn u).1.le)
  have hc := mul_le_mul_of_nonneg_right (L78_aux19 hn h u) (L78_aux11 hn (109/100)).le
  rw [L78_aux13 hn] at hc
  have h1 : 2 * powN n (-996/1000+109/100) ≤ powN n (1/10) :=
    L78_aux14 hn (by norm_num) (by norm_num)
  have h2 : powN n (7/100) ≤ powN n (-996/1000+109/100) :=
    L78_aux12 hn (by norm_num)
  linarith only [hc,hm,h1,h2]
theorem L81_aux2 {G J : Graph n} (h : G ≤ J) {U : Block n} (hi : indep J U) :
    indep G U :=
  fun x hx y hy hxy => hi x hx y hy (SimpleGraph.le_iff_adj.mp h x y hxy)
theorem L81_aux3 {x y : Fin n} (hxy : x ≠ y) {G : Graph n} {U : Block n}
    (h : ({x,y} : Block n) ∉ pairs U) (hi : indep G U) :
    indep (G ⊔ SimpleGraph.edge x y) U := by
  intro v hv w hw he
  rcases (SimpleGraph.sup_adj _ _ _ _).mp he with he|he
  · exact hi v hv w hw he
  apply h
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,Finset.card_pair hxy⟩
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ((SimpleGraph.edge_adj _ _ _ _).mp he).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases ha with rfl|rfl <;> assumption
theorem L81_aux4 {x y : Fin n} (hxy : x ≠ y) {G : Graph n} {P : Fam n}
    (h : ({x,y} : Block n) ∉ inside P) (hi : proper G P) :
    proper (G ⊔ SimpleGraph.edge x y) P :=
  fun U hu => L81_aux3 hxy (fun he => h (Finset.mem_biUnion.mpr ⟨U,hu,he⟩)) (hi U hu)
theorem L81_aux5 {x y : Fin n} (hxy : x ≠ y) {G : Graph n}
    (h : ({x,y} : Block n) ∉ inside H) (hg : G ∈ fibers b H) :
    G ⊔ SimpleGraph.edge x y ∈ fibers b H := by
  simp only [fibers,fiber,Finset.mem_filter,Finset.mem_univ,true_and] at hg ⊢
  have hp : proper G H := by
    intro U hu
    rw [← hg] at hu
    simp only [family,Finset.mem_filter] at hu
    exact hu.2.2
  have hp' := L81_aux4 hxy h hp
  ext U
  constructor
  · intro hu
    rw [← hg]
    simp only [family,Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
    exact ⟨hu.1,L81_aux2 le_sup_left hu.2⟩
  intro hu
  have hi := hp' U hu
  rw [← hg] at hu
  simp only [family,Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
  exact ⟨hu.1,hi⟩
theorem L81_aux6 {x y : Fin n} {G J : Graph n}
    (hg : indep G {x,y}) (hj : indep J {x,y})
    (he : G ⊔ SimpleGraph.edge x y = J ⊔ SimpleGraph.edge x y) : G = J := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  by_cases hp : (SimpleGraph.edge x y).Adj u v
  · have hs : u ∈ ({x,y} : Block n) ∧ v ∈ ({x,y} : Block n) := by
      rcases ((SimpleGraph.edge_adj _ _ _ _).mp hp).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    exact iff_of_false (hg _ hs.1 _ hs.2) (hj _ hs.1 _ hs.2)
  simpa only [SimpleGraph.sup_adj,hp,or_false] using
    (show (G ⊔ SimpleGraph.edge x y).Adj u v ↔ (J ⊔ SimpleGraph.edge x y).Adj u v by rw [he])
theorem L81_aux7 (w : Graph n → ℝ) (hw : ∀ G, 0 ≤ w G)
    (hm : ∀ G J, G ≤ J → w G ≤ w J) (s : Finset (Graph n)) (x y : Fin n) (hxy : x ≠ y)
    (hs : ∀ G ∈ s, G ⊔ SimpleGraph.edge x y ∈ s) :
    (∑ G ∈ s with indep G {x,y}, w G) * 2 ≤ ∑ G ∈ s, w G := by
  let A := s.filter fun G => indep G {x,y}
  let B := s.filter fun G => ¬ indep G {x,y}
  let f := fun G : Graph n => G ⊔ SimpleGraph.edge x y
  have hsub : A.image f ⊆ B := by
    apply Finset.image_subset_iff.mpr
    intro G hG
    refine Finset.mem_filter.mpr ⟨hs G (Finset.mem_filter.mp hG).1,?_⟩
    intro hi
    apply hi x (by simp) y (by simp)
    exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr
      ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hxy⟩))
  have hinj : Set.InjOn f A :=
    fun _ hG _ hJ he => L81_aux6 (Finset.mem_filter.mp hG).2 (Finset.mem_filter.mp hJ).2 he
  have hle : ∑ G ∈ A, w G ≤ ∑ G ∈ B, w G := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun G _ _ => hw G)
    rw [Finset.sum_image hinj]
    exact Finset.sum_le_sum fun G _ => hm _ _ le_sup_left
  have he : (∑ G ∈ A, w G) + (∑ G ∈ B, w G) = ∑ G ∈ s, w G :=
    Finset.sum_filter_add_sum_filter_not s (fun G => indep G {x,y}) w
  change (∑ G ∈ A, w G) * 2 ≤ _
  linarith only [he,hle]
theorem L81_aux8 (w : Graph n → ℝ) (hw : ∀ G, 0 ≤ w G)
    (hm : ∀ G J, G ≤ J → w G ≤ w J) (b : ℕ) (H P W : Fam n)
    (hs : ∀ e ∈ W, e.card = 2 ∧ e ∉ inside P ∪ inside H) :
    (∑ G ∈ fibers b H with proper G P ∧ proper G W, w G) * pwr W.card ≤
      ∑ G ∈ fibers b H with proper G P, w G := by
  induction W using Finset.induction_on with
  | empty =>
    have hem : ((fibers b H).filter fun G => proper G P ∧ proper G ∅) =
        (fibers b H).filter (fun G => proper G P) := by
      ext G
      simp only [Finset.mem_filter]
      simp [proper]
    rw [hem]
    simp [pwr]
  | @insert e W he ih =>
    obtain ⟨hc,hno⟩ := hs e (Finset.mem_insert_self _ _)
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hc
    have hs' := fun a (ha : a ∈ W) => hs a (Finset.mem_insert_of_mem ha)
    have hW : ({x,y} : Block n) ∉ inside W := by
      intro h
      obtain ⟨U,hU,hsub⟩ := Finset.mem_biUnion.mp h
      have heq := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp hsub).1
        (show U.card ≤ ({x,y} : Block n).card by rw [(hs' _ hU).1,hc])
      exact he (heq.symm ▸ hU)
    let s := (fibers b H).filter fun G => proper G P ∧ proper G W
    have hf (G : Graph n) (hG : G ∈ s) : G ⊔ SimpleGraph.edge x y ∈ s := by
      obtain ⟨hg,hp,hw⟩ := Finset.mem_filter.mp hG
      exact Finset.mem_filter.mpr ⟨L81_aux5 hxy (fun h => hno (Finset.mem_union.mpr (Or.inr h))) hg,
        L81_aux4 hxy (fun h => hno (Finset.mem_union.mpr (Or.inl h))) hp,L81_aux4 hxy hW hw⟩
    have hset : ((fibers b H).filter fun G => proper G P ∧ proper G (insert {x,y} W)) =
        s.filter fun G => indep G {x,y} := by
      ext G
      simp only [s,Finset.mem_filter]
      simp [proper,and_assoc,and_left_comm,and_comm]
    rw [hset,Finset.card_insert_of_notMem he]
    have hp : pwr (W.card+1) = 2*pwr W.card := by unfold pwr; rw [pow_succ,mul_comm]
    rw [hp,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (L81_aux7 w hw hm s x y hxy hf)
      (show 0 ≤ pwr W.card by unfold pwr; positivity)).trans (ih hs')
theorem L81_aux9 (b : ℕ) (H P Q : Fam n) (w : Graph n → ℝ)
    (hw : ∀ G, 0 ≤ w G) (hm : ∀ G J, G ≤ J → w G ≤ w J) :
    av (fibers b H) (fun G => if proper G P ∧ proper G Q then w G else 0) ≤
      av (fibers b H) (fun G => if proper G P then w G else 0) * agreeCost H P Q := by
  let W := inside Q \ (inside P ∪ inside H)
  have hs (e : Block n) (he : e ∈ W) : e.card = 2 ∧ e ∉ inside P ∪ inside H := by
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp he
    exact ⟨(Finset.mem_powersetCard.mp hu).2,hn⟩
  have hp : 0 < pwr W.card := by unfold pwr; positivity
  have ht : ((fibers b H).filter fun G => proper G P ∧ proper G Q) ⊆
      (fibers b H).filter fun G => proper G P ∧ proper G W := by
    intro G hG
    obtain ⟨hg,hp,hq⟩ := Finset.mem_filter.mp hG
    refine Finset.mem_filter.mpr ⟨hg,hp,?_⟩
    intro e he
    obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1
    have heU := (Finset.mem_powersetCard.mp hu).1
    exact fun x hx y hy => hq U hU x (heU hx) y (heU hy)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg ht (fun G _ _ => hw G)
  have hh' := (mul_le_mul_of_nonneg_right hh hp.le).trans (L81_aux8 w hw hm b H P W hs)
  unfold av agreeCost
  rw [← Finset.sum_filter,← Finset.sum_filter,div_mul_eq_mul_div,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hp).mpr hh') (by positivity)
theorem L81_aux10 (u : Batch n b k y H M K r) :
    let c := b-1
    let V := nu M c
    let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
    0 ≤ q ∧ 2*(q*V*d c - edgesIn c r)/d M ≤ 0 := L78_aux59 u
theorem L81_aux11 (b : ℕ) (H : Fam n) (R : Block n) {q h : ℝ}
    (hq : 0 ≤ q) (hh : h ≤ 0) {G J : Graph n} (hg : G ≤ J) :
    domainTilt b H R q h G ≤ domainTilt b H R q h J := by
  have hm (s : Fam n) : num s (indep J) ≤ num s (indep G) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro U hu
    obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu,L81_aux2 hg hi⟩
  exact Real.exp_le_exp.mpr (sub_le_sub (sub_le_sub (mul_le_mul_of_nonpos_left (hm _) hh)
    (mul_le_mul_of_nonneg_left (hm _) hq)) le_rfl)
theorem L81_aux12 (hn : cutoff ≤ n) :
    Real.exp (powN n (1/5)) / Real.exp (-powN n (1/10)) * 2 ≤
      Real.exp (2*powN n (1/5)) := by
  have hp : 1 ≤ powN n (1/10) := Real.one_le_rpow (L78_aux8 hn).1.le (by norm_num)
  have he : 2 * powN n (1/10) ≤ powN n (1/5) := L78_aux14 hn (by norm_num) (by norm_num)
  rw [← Real.exp_sub,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (by norm_num),Real.log_exp,Real.log_exp]
  linarith only [hp,he,Real.log_two_lt_d9]
theorem L81_aux13 (hn : cutoff ≤ n) (b : ℕ) (H P Q : Fam n)
    (w t v : Graph n → ℝ) (a : ℝ) (ha : 0 ≤ a) (hw : ∀ G, 0 ≤ w G)
    (hm : ∀ G J, G ≤ J → w G ≤ w J)
    (ht : ∀ G, t G * v G ≤
      Real.exp (powN n (1/5)) / Real.exp (-powN n (1/10)) *
        (if proper G P ∧ proper G Q then w G else 0))
    (hu : av (fibers b H) (fun G => if proper G P then w G else 0) ≤ 2 * a) :
    av (fibers b H) (fun G => t G * v G) ≤
      a * Real.exp (2*powN n (1/5)) * agreeCost H P Q := by
  let C := Real.exp (powN n (1/5)) / Real.exp (-powN n (1/10))
  have hc : 0 ≤ C := by unfold C; positivity
  have hp : 0 ≤ agreeCost H P Q := by unfold agreeCost pwr; positivity
  calc
    _ ≤ C * av (fibers b H) (fun G => if proper G P ∧ proper G Q then w G else 0) := by
      unfold av
      rw [← mul_div_assoc,Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ht G) (by positivity)
    _ ≤ C * (2*a * agreeCost H P Q) := mul_le_mul_of_nonneg_left
      ((L81_aux9 b H P Q w hw hm).trans (mul_le_mul_of_nonneg_right hu hp)) hc
    _ = a * (C*2) * agreeCost H P Q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L81_aux12 hn) ha) hp
theorem L81_aux14 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r)
    (ha : Normal b H M K r) (hs : Singles b k y H M K r) :
    (denseTrial b k y H M K r).Close (fibers b H) := by
  intro i hi j hj _
  let c := b-1
  let V := nu M c
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let t := 2*(q*V*d c-edgesIn c r)/d M
  let A := fun i : Item n => domainTilt b H (leftV i.1) q t
  let z := fun i : Item n => normalizer b H K r (leftV i.1)
  let w := fun G => A i G / z i
  have hq : 0 ≤ q := (L81_aux10 u).1
  have ht : t ≤ 0 := (L81_aux10 u).2
  have hzi : 0 < z i := (ha _ (L79_aux5 hi).2.1).1
  have hzj : 0 < z j := (ha _ (L79_aux5 hj).2.1).1
  have hw (G : Graph n) : 0 ≤ w G := div_nonneg (Real.exp_pos _).le hzi.le
  have hm (G J : Graph n) (hg : G ≤ J) : w G ≤ w J :=
    div_le_div_of_nonneg_right (L81_aux11 _ _ _ hq ht hg) hzi.le
  have hr : 0 ≤ (denseTrial b k y H M K r).raw i :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (L79_aux4 _ _ _)) hzi.le
  refine L81_aux13 hn b H i.2 j.2 w _ _ _ hr hw hm ?_ ?_
  · intro G
    by_cases hP : proper G i.2
    · by_cases hQ : proper G j.2
      · rw [if_pos ⟨hP,hQ⟩,mul_comm]
        have h1 : (denseTrial b k y H M K r).term i G ≤ w G := by
          simp only [denseTrial, if_pos hP]
          exact div_le_div_of_nonneg_right (min_le_left _ _) hzi.le
        have h2 : (denseTrial b k y H M K r).term j G ≤
            Real.exp (powN n (1/5)) / Real.exp (-powN n (1/10)) := by
          simp only [denseTrial, if_pos hQ]
          exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hzj.le)
            (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
              (L81_aux1 u hn h ha (L79_aux5 hj).1))
        exact mul_le_mul h2 h1 (L80_aux1 ha hi G).1 (by positivity)
      simp [denseTrial,hQ]
    simp [denseTrial,hP]
  · have hh := (abs_le.mp (hs i hi).1).2
    have he : eps n / 2 ≤ 1 := by
      unfold eps
      linarith only [show err n ≤ 1/100 from min_le_left _ _]
    have hu : av (fibers b H) (fun G => plainTerm b y H M K r i G 1) ≤
        2 * (denseTrial b k y H M K r).raw i := by
      linarith only [hh,mul_le_mul_of_nonneg_right he hr]
    simpa only [plainTerm,pow_one,w,A,z,t,q,V,c] using hu
theorem L81 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (u : Batch n b k y H M K r) (ht : bitTilt b H) (ha : Normal b H M K r)
    (hf : Forcing b H M K r) (loss : BitLoss) :
    (denseTrial b k y H M K r).Close (fibers b H) := by
  exact L81_aux14 hn h u ha (L78 hn h hm u ht ha hf loss)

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
theorem OMA.solution : OMA.R_erdos_1156_R3_H4_R1.H2 := by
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
  have hz := L78 hn h hm u ht ha hf loss
  exact ⟨L79 hn h u ha hz, L81 hn h hm u ht ha hf loss⟩
