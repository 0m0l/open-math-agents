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
def Trial.FarSum (T : Trial n) : Prop :=
  (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j, T.raw i * T.raw j * T.farCost i j)
    ≤ (1+eps n)*T.norm^2
def Trial.CloseSum (T : Trial n) : Prop :=
  ∀ i ∈ T.C, (∑ j ∈ T.C with T.near i j, T.nearCost i j) ≤ T.cap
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
section
open Real Finset
open Nat (cast_add cast_le cast_mul cast_nonneg cast_ofNat cast_one cast_pos cast_sub cast_succ
 cast_sum cast_zero choose_eq_zero_of_lt choose_le_choose choose_le_pow choose_mul choose_one_right choose_pos choose_succ_right_eq choose_succ_succ choose_two_right
 descFactorial_eq_factorial_mul_choose descFactorial_le_pow descFactorial_succ factorial_pos factorial_succ)
variable (hn:cutoff≤ n) (h:Dense n b y) (hm:margin y) (cat:Catalog n) (u:Batch n b k y H M K r)
theorem L83_m1 (D:Finset (Fam n)) (K c:ℕ) (r:Profile)
  (ok:Fam n→Prop) (Z:Item n→ℝ):
  (∑ i∈tokens D K c r ok,Z i) =
   ∑ X∈D,∑ P∈shapes (leftV X) K c r with ok P,Z (X,P):=by
 apply sum_finset_product
 intro i
 simp only[tokens,mem_filter,mem_univ,true_and]
theorem L83_m2 (b:ℕ) (H P:Fam n):0≤ partWeight b H P:=by
 unfold partWeight
 split
 ·apply prod_nonneg
  intro e _
  split
  ·norm_num
  ·exact (exp_pos _).le
 ·exact le_rfl
theorem L83_m3 {α:Type} (A:Finset α) (w z:α→ℝ) (ok:α→Prop)
  (a B m:ℝ) (ha:0≤ a) (hb:0≤B)
  (hA:(A.card:ℝ)≤ m) (hw:0< av A w)
  (hz:(∑ x∈A with ok x,w x*z x)≤B*(∑ x∈A,w x)):
  (∑ x∈A with ok x,a*w x/av A w*z x)≤ m*a*B:=by
 have hn:(A.card:ℝ)≠0:=by
  intro h
  unfold av at hw
  rw[h,div_zero] at hw
  exact lt_irrefl _ hw
 have he:(∑ x∈A,w x)=av A w*A.card:=
  (div_eq_iff hn).mp rfl
 calc
  _=a/av A w*∑ x∈A with ok x,w x*z x:=by
   rw[mul_sum]
   apply sum_congr rfl
   intro x _
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc]
  _≤ a/av A w*(B*(∑ x∈A,w x)):=
   mul_le_mul_of_nonneg_left hz (div_nonneg ha hw.le)
  _=(A.card:ℝ)*a*B:=by
   rw[he]
   field_simp
  _≤ m*a*B:=
   mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA ha) hb
theorem L83_m4 (ha:Normal b H M K r)
  (hc:∀ R:Block n,R.card=M →
   ((shapes R K (b-1) r).card:ℝ)≤ multiplicity M (b-1) r)
  (Z:Item n→ℝ) (B:ℝ) (hb:0≤B)
  (hz:∀ X∈retained b k y H M K,
   (∑ P∈shapes (leftV X) K (b-1) r with admB b H P,partWeight b H P*Z (X,P)) ≤
    B*(∑ P∈shapes (leftV X) K (b-1) r,partWeight b H P)):
  let T:=denseTrial b k y H M K r
  (∑ i∈T.C,T.raw i*Z i)≤T.norm*B:=by
 let c:=b-1
 let D:=retained b k y H M K
 let f:=edgesIn c r
 let a:=exp (-f*log 2-f^2/(2*d M)-(r c:ℝ)^2/(2*nu M c)-r c*n/pwr c)
 let g:=fun i:Item n=>
  a*partWeight b H i.2/normalizer b H K r (leftV i.1)*Z i
 change (∑ i∈tokens D K c r (admB b H),g i) ≤
  (D.card:ℝ)*multiplicity M c r*a*B
 rw[L83_m1]
 calc
  _≤∑ _X∈D,multiplicity M c r*a*B:=by
   apply sum_le_sum
   intro X hx
   have hM:(leftV X).card=M:=(mem_filter.mp hx).2.1
   exact L83_m3 _ (partWeight b H) (fun P=>Z (X,P)) (admB b H)
    a B _ (exp_pos _).le hb (hc _ hM) (ha _ hM).1 (hz X hx)
  _=_:=by rw[sum_const,nsmul_eq_mul,←mul_assoc,←mul_assoc]
theorem L83_m5 (ha:Normal b H M K r)
  (hc:∀ R:Block n,R.card=M →
   ((shapes R K (b-1) r).card:ℝ)≤ multiplicity M (b-1) r)
  (hrow:let T:=denseTrial b k y H M K r
      ∀ i∈T.C,∀ X∈retained b k y H M K,
       (∑ Q∈shapes (leftV X) K (b-1) r with admB b H Q,partWeight b H Q *
        (if ¬ T.near i (X,Q) then T.farCost i (X,Q) else 0)) ≤
       (1+eps n)*(∑ Q∈shapes (leftV X) K (b-1) r,partWeight b H Q)):
  (denseTrial b k y H M K r).FarSum:=by
 let T:=denseTrial b k y H M K r
 have hB:0≤1+eps n:=
  add_nonneg zero_le_one (div_nonneg (L11 n) (by positivity))
 have hp:∀ i∈T.C,0≤T.raw i:=by
  intro i hi
  have hx:i.1∈retained b k y H M K:=(mem_filter.mp hi).2.1
  have hM:(leftV i.1).card=M:=(mem_filter.mp hx).2.1
  exact div_nonneg (mul_nonneg (exp_pos _).le (L83_m2 b H i.2)) (ha _ hM).1.le
 have hsum:(∑ i∈T.C,T.raw i)≤T.norm:=by
  have h:=L83_m4 (k:=k) (y:=y) ha hc (fun _=>1) 1 zero_le_one (by
   intro X _
   simp only[mul_one,one_mul]
   exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun P _ _=>L83_m2 b H P))
  simpa only [mul_one] using h
 have hn:0≤T.norm:=(sum_nonneg hp).trans hsum
 change (∑ i∈T.C,∑ j∈T.C with ¬ T.near i j,
  T.raw i*T.raw j*T.farCost i j)≤(1+eps n)*T.norm^2
 calc
  _≤∑ i∈T.C,T.raw i*(T.norm*(1+eps n)):=by
   apply sum_le_sum
   intro i hi
   let Z:=fun j:Item n=> if ¬ T.near i j then T.farCost i j else 0
   have hh:(∑ j∈T.C,T.raw j*Z j)≤T.norm*(1+eps n):=
    L83_m4 (k:=k) (y:=y) ha hc Z _ hB (hrow i hi)
   refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (hp i hi))
   rw[sum_filter,mul_sum]
   apply sum_congr rfl
   intro j _
   by_cases hj:¬ T.near i j
   ·simp only[Z,if_pos hj,mul_assoc]
   ·simp only[Z,if_neg hj,mul_zero]
  _=(∑ i∈T.C,T.raw i)*(T.norm*(1+eps n)):=(sum_mul ..).symm
  _≤T.norm*(T.norm*(1+eps n)):=
   mul_le_mul_of_nonneg_right hsum (mul_nonneg hn hB)
  _=_:=by rw[sq,←mul_assoc,mul_comm]
theorem L83_m6:
  log (31/50)≤-(477/1000) ∧
  log (1/50)≤-(39/10)∧-4≤ log (1/50):=by
 have h (x:ℝ) (hx:0< x) (i j:ℕ):
   i*log x+j*log 2≤ x^i*2^j-1:=by
  have ht:=log_le_sub_one_of_pos (show (0:ℝ)< x^i*2^j by positivity)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow] at ht
 refine ⟨?_,?_,?_⟩
 ·have ht:=h (31/50) (by positivity) 3 2
  rw[cast_ofNat,cast_ofNat] at ht
  linarith only[ht,log_two_gt_d9]
 ·have ht:=h (1/50) (by positivity) 3 17
  rw[cast_ofNat,cast_ofNat] at ht
  linarith only[ht,log_two_gt_d9]
 ·have ht:=log_le_sub_one_of_pos (show (0:ℝ)<50/2^6 by positivity)
  rw[log_div (by positivity) (by positivity),log_pow,cast_ofNat] at ht
  rw[one_div,log_inv]
  linarith only[ht,log_two_lt_d9]
theorem L83_m7 {l r z a b c d:ℝ} (hl:0≤ l) (hr:0≤ r)
  (hz:z∈Set.Icc l r) (ha:0≤ a)
  (h₁:a*(l*log l)+b*l+c≤ d)
  (h₂:a*(r*log r)+b*r+c≤ d):
  a*(z*log z)+b*z+c≤ d:=by
 have hc:ConvexOn ℝ (Set.Ici 0) (fun x=> a*(x*log x)+b*x+c):=by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv huv
  have he:=convexOn_mul_log.2 hx hy hu hv huv
  simp only[smul_eq_mul] at he ⊢
  linarith only[mul_le_mul_of_nonneg_left he ha,congrArg (fun t=> c*t) huv]
 exact (hc.le_max_of_mem_Icc hl hr hz).trans (max_le h₁ h₂)
theorem L83_m8 {v:ℝ} (hv:0≤ v) (hw:v≤38/100):
  (1-v)*log (1-v)≤-(77/100)*v:=by
 have he:=L83_m7 (l:=31/50) (r:=1) (a:=1) (b:=-(77/100)) (c:=77/100)
  (d:=0) (by norm_num) (by norm_num)
  (show 1-v∈Set.Icc _ _ from ⟨by linarith,by linarith⟩) (by norm_num)
  (by linarith only[L83_m6.1]) (by rw[log_one]; norm_num)
 linarith
theorem L83_m9 {z:ℝ} (hl:1/50≤ z) (hr:z≤31/50):
  653/1000*(z*log z)+261/1000*z+30/1000*(1-z)≤-(15/1000):=by
 have he:=L83_m7 (l:=1/50) (r:=31/50) (a:=653/1000) (b:=231/1000)
  (c:=30/1000) (d:=-(15/1000)) (by norm_num) (by norm_num)
  (show z∈Set.Icc _ _ from ⟨hl,hr⟩) (by norm_num)
  (by linarith only[L83_m6.2.1]) (by linarith only[L83_m6.1])
 linarith
theorem L83_m10 {z β:ℝ} (hl:1/50≤ z) (hr:z≤31/50)
  (hβ:β≤86/1000):
  z*log z+log 2/2*(β*(1-z)+z*(3/4-log z))≤-(15/1000):=by
 have hp:0≤ z:=by linarith
 have ht:0≤1-z:=by linarith
 have hn:z*log z≤0:=
  mul_nonpos_of_nonneg_of_nonpos hp (log_nonpos hp (by linarith))
 have hL:=log_two_lt_d9
 have hb:log 2/2*β≤30/1000:=by
  have he:=mul_le_mul_of_nonneg_left hβ
   (by linarith only[log_two_gt_d9]:0≤ log 2/2)
  linarith
 have h₁:=mul_le_mul_of_nonneg_right hb ht
 have h₂:=mul_le_mul_of_nonneg_right (show log 2/2*(3/4)≤261/1000 by linarith) hp
 have h₃:=mul_le_mul_of_nonpos_right (show 653/1000≤1-log 2/2 by linarith) hn
 linarith only[h₁,h₂,h₃,L83_m9 hl hr]
theorem L83_m11:0< log 2:=log_pos one_lt_two
theorem L83_m12 (n:ℕ):L n*log 2=log n:=
 div_mul_cancel₀ _ L83_m11.ne'
include hn in
theorem L83_m13:
  (0<(n:ℝ)∧30000000≤ log n)∧100000000000000000000≤L n ∧
  L n≤2*log n:=by
 have tower (a j:ℕ):a≤(fun t:ℕ=>2^t)^[j] a:=by
  induction j with
  | zero=> exact le_rfl
  | succ j ih=>
   rw[Function.iterate_succ_apply']
   exact ih.trans Nat.lt_two_pow_self.le
 have hpow (m:ℕ) (hm:100000000000000000000≤ m) (hmn:2^m≤ n):
   0<(n:ℝ)∧100000000000000000000≤L n:=by
  have hu:(2:ℝ)^m≤ n:=by exact_mod_cast hmn
  have hp:(0:ℝ)<2^m:=by positivity
  refine ⟨hp.trans_le hu,?_⟩
  have hl:=log_le_log hp hu
  rw[log_pow] at hl
  exact le_trans (by exact_mod_cast hm:(100000000000000000000:ℝ)≤ m)
   ((le_div_iff₀ L83_m11).mpr hl)
 have htop (m:ℕ) (hm:68≤ m):100000000000000000000≤(2:ℕ)^m:=
  (by decide:100000000000000000000≤(2:ℕ)^68).trans
   (Nat.pow_le_pow_right (by decide) hm)
 have hh (a:ℕ):(2:ℕ)^(2^a:ℕ)≤(fun t:ℕ=>2^t)^[5] a:=by
  rw[show (5:ℕ)=3+2 by rfl,Function.iterate_add_apply]
  exact tower ((fun t:ℕ=>2^t)^[2] a) 3
 obtain ⟨hp,hL⟩:=hpow _ (htop 10000 (by decide)) ((hh 10000).trans hn)
 clear hn htop
 have he:=L83_m12 n
 have ht:=mul_le_mul_of_nonneg_left log_two_gt_d9.le
  (show 0≤L n by linarith only[hL])
 exact ⟨⟨hp,by linarith only[he,ht,hL]⟩,hL,by linarith only[he,ht,hL]⟩
include hn in
theorem L83_m14:
  1000*(log n)^2≤ powN n (1/1000)∧700*log n≤ powN n (1/1000):=by
 obtain ⟨⟨hp,hl⟩,hL,hL'⟩:=L83_m13 hn
 have h1:=pow_div_factorial_le_exp (log n*(1/1000)) (by linarith only[hl]) 3
 norm_num [Nat.factorial] at h1
 have h2:=mul_le_mul_of_nonneg_right (show 10000000000000≤ log n by
  linarith only[hL,hL']) (sq_nonneg (log n))
 have h3:1000*(log n)^2≤ powN n (1/1000):=by
  unfold powN
  rw[rpow_def_of_pos hp]
  linarith only[h1,h2,sq_nonneg (log n)]
 exact ⟨h3,by linarith only[h3,hl,sq_nonneg (log n-1)]⟩
include hn in
theorem L83_m15 {x y:ℝ} (h:x≤ y):powN n x≤ powN n y:=by
 obtain ⟨hp,hl⟩:=(L83_m13 hn).1
 exact rpow_le_rpow_of_exponent_le
  (by linarith only[hl,log_le_sub_one_of_pos hp]:(1:ℝ)≤ n) h
include hn in
theorem L83_m16:
  (0<(n:ℝ)∧30000000≤ log n) ∧
  0≤ powN n (-1/100)∧7*powN n (-1/100)≤ eps n:=by
 obtain ⟨hp,hl⟩:=(L83_m13 hn).1
 refine ⟨⟨hp,hl⟩,?_⟩
 have hex:=(L83_m14 hn).2.trans (L83_m15 hn (by norm_num:(1:ℝ)/1000≤1/100))
 unfold powN at hex
 rw[rpow_def_of_pos hp] at hex
 refine ⟨rpow_nonneg (cast_nonneg _) _,?_⟩
 unfold eps err powN
 rw[min_eq_right (show (1:ℝ)/log n≤1/100 from
  (div_le_iff₀ (by linarith:0< log n)).mpr (by linarith)),
  rpow_def_of_pos hp,show log n*(-1/100)=-(log n*(1/100)) by ring,
  exp_neg]
 have hlog:0< log n:=by linarith
 rw[show log n*(1/100)=log n/100 by ring] at hex
 field_simp
 linarith only[hex]
theorem L83_m17 {x δ:ℝ} (hx:|x|≤δ) (hd:δ≤1):
  exp x≤1+x+δ^2:=by
 have h:=(le_abs_self _).trans (exp_bound (hx.trans hd) (by decide:0<2))
 norm_num [sum_range_succ,Nat.factorial] at h
 have hh:=pow_le_pow_left₀ (abs_nonneg x) hx 2
 norm_num at hh
 linarith only[h,hh,sq_nonneg δ]
theorem L83_m18 {x:ℝ} (hx:0≤ x) (h:x≤1):
  exp x≤1+2*x:=by
 have he:=L83_m17 (abs_of_nonneg hx).le h
 linarith only[he,mul_le_mul_of_nonneg_left h hx]
theorem L83_m19 {s:ℝ} (hs:0≤ s) (he:7*s≤ eps n):
  exp (2*s)+3*s≤1+eps n:=by
 have hb:eps n≤1/10000:=by
  unfold eps
  linarith only[show err n≤1/100 from min_le_left _ _]
 have hw:=L83_m18 (mul_nonneg zero_le_two hs) (by linarith)
 linarith only[he,hw]
theorem L83_m20 {α:Type} (S:Finset α) (w g B:α→ℝ)
  (small far:α→Prop) (A D s W:ℝ)
  (hw:∀ x∈S,0≤ w x) (hB:∀ x∈S,0≤B x) (hW:0≤W) (ha:0≤A)
  (hs:0≤ s) (he:7*s≤ eps n)
  (hsmall:(∑ x∈S with small x,w x*exp (g x))≤ exp (A+s)*W)
  (hbad:(∑ x∈S with small x∧B x<D-s,w x*exp (g x+D))≤ s*W)
  (htail:(∑ x∈S with ¬ small x∧far x,w x*exp (g x+D))≤2*s*W):
  (∑ x∈S,w x*(if far x then exp (g x+D-A-B x) else 0)) ≤
   (1+eps n)*W:=by
 have hpt (x:α) (hx:x∈S) (hb:0≤B x):
   w x*exp (g x+D-A-B x)≤ w x*exp (g x+D):=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (hw _ hx)
 have hp:(∑ x∈S,w x*(if far x then exp (g x+D-A-B x) else 0)) ≤
   exp (s-A)*(∑ x∈S with small x,w x*exp (g x)) +
   (∑ x∈S with small x∧B x<D-s,w x*exp (g x+D)) +
   (∑ x∈S with ¬ small x∧far x,w x*exp (g x+D)):=by
  simp only[sum_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have non:=mul_nonneg (exp_pos (s-A)).le
   (mul_nonneg (hw x hx) (exp_pos (g x)).le)
  have non':=mul_nonneg (hw x hx) (exp_pos (g x+D)).le
  by_cases hf:far x
  ·rw[if_pos hf]
   by_cases h:small x
   ·rw[if_pos h,if_neg (show ¬(¬ small x∧far x) from fun a=> a.1 h),add_zero]
    by_cases h':B x<D-s
    ·rw[if_pos (And.intro h h')]
     exact (hpt x hx (hB x hx)).trans (le_add_of_nonneg_left non)
    rw[if_neg (show ¬(small x∧B x<D-s) from fun a=> h' a.2),add_zero,
     mul_left_comm,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (hw x hx)
   ·rw[if_neg h,if_neg (show ¬ (small x∧B x<D-s) from fun a=> h a.1),
     if_pos (And.intro h hf),mul_zero,zero_add,zero_add]
    exact hpt x hx (hB x hx)
  ·rw[if_neg hf,mul_zero]
   split_ifs <;> positivity
 refine hp.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsmall
  (exp_pos _).le) hbad) htail).trans ?_)
 rw[←mul_assoc,←exp_add,show s-A+(A+s)=2*s by ring]
 have hz:=mul_le_mul_of_nonneg_right (L83_m19 hs he) hW
 linarith only[hz]
theorem L83_m21 (c i:ℕ) (r:Profile) (hi:i∈Icc 1 c) (hr:0< r i):
  let s:Profile:=fun j=> if j=i then r j-1 else r j
  (∏ j∈Icc 1 c,j.factorial ^ r j*(r j).factorial) =
   r i*i.factorial*(∏ j∈Icc 1 c,j.factorial ^ s j*(s j).factorial):=by
 intro s
 let f:=fun j:ℕ=> j.factorial ^ r j*(r j).factorial
 let g:=fun j:ℕ=> j.factorial ^ s j*(s j).factorial
 let I:=Icc 1 c
 have he:(∏ j∈I.erase i,f j)=∏ j∈I.erase i,g j:=by
  apply prod_congr rfl
  intro j hj
  simp only[f,g,s,if_neg (mem_erase.mp hj).1]
 have hp:f i=r i*i.factorial*g i:=by
  have hu:r i-1+1=r i:=by omega
  have hv:(r i).factorial=r i*(r i-1).factorial:=by
   simpa only [hu] using factorial_succ (r i-1)
  have hw:i.factorial ^ r i=i.factorial ^ (r i-1)*i.factorial:=by
   simpa only [hu] using pow_succ i.factorial (r i-1)
  simp only[f,g,s,if_true,hv,hw]
  ac_rfl
 change (∏ j∈I,f j)=r i*i.factorial*∏ j∈I,g j
 rw[←prod_erase_mul I f hi,←prod_erase_mul I g hi,he,hp]
 ac_rfl
theorem L83_m22 (S:Finset (Fam n)) (R:Block n) (i m:ℕ)
  (hs:∀ P∈S,(∀ U∈P,U⊆R)∧(P.filter fun V=>V.card=i).card=m):
  (∑ U∈R.powersetCard i,(S.filter fun P=>U∈P).card)=S.card*m:=by
 simp only[card_filter]
 rw[sum_comm]
 apply sum_const_nat
 intro P hP
 have he:((R.powersetCard i).filter fun U=>U∈P)=P.filter fun V=>V.card=i:=by
  ext V
  simp only[mem_filter,mem_powersetCard]
  exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨(hs P hP).1 V h.1,h.2⟩,h.1⟩⟩
 rw[←card_filter,he,(hs P hP).2]
theorem L83_m23 (R:Block n) (K c:ℕ) (r:Profile) (S:Finset (Fam n))
  (hs:∀ P∈S,P.card=K∧disj P ∧
   (∀ U∈P,U⊆R∧U.card∈Icc 1 c) ∧
   ∀ i∈Icc 1 c,(P.filter fun V=>V.card=i).card=r i):
  S.card*(∏ j∈Icc 1 c,j.factorial ^ r j*(r j).factorial) ≤
   R.card.factorial:=by
 induction K generalizing R r S with
 | zero=>
  by_cases hS:S.Nonempty
  ·obtain ⟨P,hP⟩:=hS
   have h0 (Q) (hq:Q∈S):Q=∅:=card_eq_zero.mp (hs _ hq).1
   have h1:S.card≤1:=card_le_one.mpr
    (fun X hx Y hy=>(h0 X hx).trans (h0 Y hy).symm)
   have he:(∏ j∈Icc 1 c,j.factorial ^ r j*(r j).factorial)=1:=by
    apply prod_eq_one
    intro j hj
    rw[←(hs P hP).2.2.2 j hj,h0 P hP]
    simp
   rw[he,mul_one]
   exact h1.trans (factorial_pos _)
  ·simp [not_nonempty_iff_eq_empty.mp hS]
 | succ K ih=>
  by_cases hS:S.Nonempty
  ·obtain ⟨P,hP⟩:=hS
   have ht:=(hs P hP).1
   obtain ⟨U,hU⟩:=card_pos.mp (show 0<P.card by omega)
   let i:=U.card
   have hi:i∈Icc 1 c:=((hs P hP).2.2.1 U hU).2
   have hiR:i≤R.card:=card_le_card ((hs P hP).2.2.1 U hU).1
   have hr:0< r i:=by
    rw[←(hs P hP).2.2.2 i hi]
    exact card_pos.mpr ⟨U,mem_filter.mpr ⟨hU,rfl⟩⟩
   let s:Profile:=fun j=> if j=i then r j-1 else r j
   let A:=∏ j∈Icc 1 c,j.factorial ^ s j*(s j).factorial
   let E:=fun V:Block n=>S.filter fun Q=>V∈Q
   have hb (V) (hV:V∈R.powersetCard i):(E V).card*A≤(R.card-i).factorial:=by
    obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hV
    let eraseV:=fun Q:Fam n=>Q.erase V
    have hinj:Set.InjOn eraseV (E V:Set (Fam n)):=by
     intro X hx Y hy he
     have hx':V∈X:=(mem_filter.mp hx).2
     have hy':V∈Y:=(mem_filter.mp hy).2
     exact (insert_erase hx').symm.trans
      ((congrArg (fun Z=> insert V Z) he).trans (insert_erase hy'))
    rw[←card_image_of_injOn hinj,←hcard,←card_sdiff_of_subset hsub]
    apply ih (R \ V) s ((E V).image eraseV)
    intro X hx
    obtain ⟨Q,hQ,rfl⟩:=mem_image.mp hx
    obtain ⟨hQS,hVQ⟩:=mem_filter.mp hQ
    obtain ⟨hK,hd,hm,hc⟩:=hs Q hQS
    change (Q.erase V).card=K∧disj (Q.erase V)∧_
    refine ⟨by rw[card_erase_of_mem hVQ,hK]; omega,?_,?_,?_⟩
    ·intro X hX Y hY hne
     exact hd (mem_erase.mp hX).2 (mem_erase.mp hY).2 hne
    ·intro W hw
     obtain ⟨hne,hW⟩:=mem_erase.mp hw
     refine ⟨?_,(hm W hW).2⟩
     intro x h
     exact mem_sdiff.mpr ⟨(hm W hW).1 h,
      disjoint_left.mp (hd hW hVQ hne) h⟩
    ·intro j hj
     change ((Q.erase V).filter fun W=>W.card=j).card=s j
     rw[filter_erase]
     by_cases he:j=i
     ·have hv:V∈Q.filter fun W=>W.card=j:=
       mem_filter.mpr ⟨hVQ,hcard.trans he.symm⟩
      rw[card_erase_of_mem hv,hc j hj]
      simp only[s,if_pos he]
     ·have hv:V∉Q.filter fun W=>W.card=j:=by
       intro hv
       exact he ((mem_filter.mp hv).2.symm.trans hcard)
      rw[erase_eq_of_notMem hv,hc j hj]
      simp only[s,if_neg he]
   have he:(∑ V∈R.powersetCard i,(E V).card)=S.card*r i:=
    L83_m22 S R i (r i) (fun Q hQ=>
     ⟨fun V hv=>((hs Q hQ).2.2.1 V hv).1,(hs Q hQ).2.2.2 i hi⟩)
   have ht':=sum_le_sum hb
   rw[←sum_mul,he,sum_const,smul_eq_mul,card_powersetCard] at ht'
   rw[L83_m21 c i r hi hr]
   change S.card*(r i*i.factorial*A)≤_
   calc
    _=(S.card*r i*A)*i.factorial:=by ac_rfl
    _≤(R.card.choose i*(R.card-i).factorial)*i.factorial:=
     Nat.mul_le_mul_right _ ht'
    _=R.card.choose i*i.factorial*(R.card-i).factorial:=by ac_rfl
    _=_:=Nat.choose_mul_factorial_mul_factorial hiR
  ·simp [not_nonempty_iff_eq_empty.mp hS]
theorem L83_m24 {T:Block n} {Q:Fam n} {c:ℕ}
  (hq:Q∈shapes T K c r):
  disj Q∧unionV Q=T∧Q.card=K ∧
  (∀ U∈Q,U⊆T∧1≤U.card∧U.card≤ c) ∧
  (∀ i∈Icc 1 c,(Q.filter fun U=>U.card=i).card=r i):=by
 simp only[shapes,bins,mem_filter,mem_univ,true_and] at hq
 refine ⟨hq.1.1,hq.1.2.1,hq.1.2.2.1,?_,hq.2⟩
 intro U hu
 refine ⟨?_,hq.1.2.2.2 U hu⟩
 rw[←hq.1.2.1]
 exact fun z hz=> mem_biUnion.mpr ⟨U,hu,hz⟩
theorem L83_m25 (R:Block n) (K c:ℕ) (r:Profile):
  ((shapes R K c r).card:ℝ)≤ multiplicity R.card c r:=by
 have h:=L83_m23 R K c r (shapes R K c r) (by
  intro P hP
  obtain ⟨hd,_,hk,hs,hr⟩:=L83_m24 hP
  exact ⟨hk,hd,fun U hU=>⟨(hs U hU).1,mem_Icc.mpr (hs U hU).2⟩,hr⟩)
 unfold multiplicity
 apply (le_div_iff₀ (prod_pos (by
  intro i _
  exact mul_pos (pow_pos (by exact_mod_cast factorial_pos i) _)
   (by exact_mod_cast factorial_pos (r i))))).mpr
 exact_mod_cast h
theorem L83_m26 {R:Block n} {P:Fam n} {c:ℕ} (hP:P∈shapes R K c r)
  (F:ℕ→ℝ):
  (∑ U∈P,F U.card)=∑ j∈Icc 1 c,(r j:ℝ)*F j:=by
 obtain ⟨_,_,_,hsize,hr⟩:=L83_m24 hP
 have hm (U:Block n) (h:U∈P):U.card∈Icc 1 c:=
  mem_Icc.mpr (hsize _ h).2
 rw[←sum_fiberwise_of_maps_to (g:=fun U:Block n=>U.card) hm]
 apply sum_congr rfl
 intro j hj
 calc
  _=∑ _U∈P with _U.card=j,F j:=by
   apply sum_congr rfl
   intro U hU
   rw[(mem_filter.mp hU).2]
  _=_:=by rw[sum_const,nsmul_eq_mul,hr j hj]
theorem L83_m27 {R:Block n} {P:Fam n} {c:ℕ}
  (hP:P∈shapes R K c r) (hr:Rounded n M K c r)
  (hg:SubGaussian M K c) (hz:0≤ zeta M K c)
  (t:ℝ) (ht:t=1∨t=-1):
  (∑ U∈P,exp (t*((U.card:ℝ)-M/(K:ℝ)))) ≤
   K*exp (3/4)+(L n)^4*exp (10*sqrt (L n)):=by
 let I:=Icc 1 c
 let p:=distSize c (zeta M K c)
 let E:=fun j:ℕ=> exp (t*((j:ℝ)-M/(K:ℝ)))
 let B:=exp (10*sqrt (L n))
 have hp (j:ℕ):0≤ p j:=by
  have hwt (i:ℕ):0≤ wt (zeta M K c) i:=by unfold wt; positivity
  exact div_nonneg (hwt _) (sum_nonneg (fun i _=> hwt i))
 have hpt (j:ℕ) (hj:j∈I):
   (r j:ℝ)*E j≤(K:ℝ)*(p j*E j)+|(r j:ℝ)-K*p j| *B:=by
  by_cases h:0< r j
  ·have hsize:=abs_le.mp (hr.2.2.1 j hj h)
   have hu:E j≤B:=by
    apply exp_le_exp.mpr
    rcases ht with ht | ht <;> rw[ht] <;> linarith
   have hw:=mul_le_mul (le_abs_self ((r j:ℝ)-K*p j)) hu
    (exp_pos _).le (abs_nonneg _)
   linarith only[hw]
  ·rw[show r j=0 by omega,cast_zero,zero_mul]
   exact add_nonneg (mul_nonneg (cast_nonneg _) (mul_nonneg (hp j) (exp_pos _).le))
    (mul_nonneg (abs_nonneg _) (exp_pos _).le)
 have ht':3*t^2/4=3/4:=by rcases ht with ht|ht <;> rw[ht] <;> norm_num
 have hm:(∑ j∈I,p j*E j)≤ exp (3/4):=by
  have hh:=hg t
  rw[ht'] at hh
  exact hh
 change (∑ U∈P,E U.card)≤_
 rw[L83_m26 hP E]
 refine (sum_le_sum hpt).trans ?_
 rw[sum_add_distrib,←mul_sum,←sum_mul]
 exact add_le_add (mul_le_mul_of_nonneg_left hm (cast_nonneg _))
  (mul_le_mul_of_nonneg_right hr.2.2.2.2 (exp_pos _).le)
theorem L83_m28 {R:Block n} {P:Fam n} {c:ℕ}
  (hP:P∈shapes R K c r) (hR:R.card=M) (hk:0<K):
  (∑ U∈P,((U.card:ℝ)-M/(K:ℝ)))=0:=by
 obtain ⟨hd,hu,hk',_⟩:=L83_m24 hP
 have he:(∑ U∈P,U.card)=M:=by
  rw[←hR,←hu]
  exact (card_biUnion (t:=id) hd).symm
 have he':(∑ U∈P,(U.card:ℝ))=M:=by exact_mod_cast he
 rw[sum_sub_distrib,he',sum_const,nsmul_eq_mul,hk',
  mul_div_cancel₀ _ (by exact_mod_cast hk.ne':(K:ℝ)≠0),sub_self]
theorem L83_m29 {α:Type} [DecidableEq α] {P U:Finset α} (hu:U⊆P) (X:α→ℝ)
  (hx:(∑ i∈P,X i)=0) (z e:ℝ) (he0:0≤ e) (hl:1/50≤ z) (hr:z≤31/50)
  (hm:(∑ i∈P,exp (-X i))≤P.card*exp (3/4)+e):
  (∑ i∈U,X i)≤P.card*(z*(3/4-log z)) +
   e+4*|((P \ U).card:ℝ)-P.card*z|:=by
 let C:=P \ U
 let B:=z*exp (-(3/4))
 have hz:0< z:=by linarith
 have hb:0≤B:=by unfold B; positivity
 have hb':B≤1:=by
  exact (mul_le_mul_of_nonneg_left
   (exp_le_one_iff.mpr (by norm_num:-(3/4:ℝ)≤0)) hz.le).trans (by linarith)
 have hp (i:α) (_hi:i∈C):-X i≤B*exp (-X i)+(-1/4-log z):=by
  have h:=add_one_le_exp (log z+-(3/4)+-X i)
  rw[exp_add,exp_add,exp_log hz] at h
  unfold B
  linarith only[h]
 have hs:=sum_le_sum hp
 rw[sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
  sum_neg_distrib] at hs
 have he:(∑ i∈C,X i)=-(∑ i∈U,X i):=by
  rw[sum_sdiff_eq_sub hu,hx,zero_sub]
 rw[he,neg_neg] at hs
 have hh:(∑ i∈C,exp (-X i))≤P.card*exp (3/4)+e:=
  (sum_le_sum_of_subset_of_nonneg sdiff_subset
   (fun i _ _=>(exp_pos _).le)).trans hm
 have hd:B*exp (3/4)=z:=by
  unfold B
  rw[mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]
 have hlog:|-1/4-log z|≤4:=by
  have h1:=L83_m6.2.2.trans (log_le_log (by positivity) hl)
  have h2:=log_nonpos hz.le (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
 have hdiff:((C.card:ℝ)-P.card*z)*(-1/4-log z) ≤
   |(C.card:ℝ)-P.card*z| *4:=by
  refine (le_abs_self _).trans ?_
  rw[abs_mul]
  exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
 change _≤_+_+4*|(C.card:ℝ)-P.card*z|
 have hmul:=mul_le_mul_of_nonneg_left hh hb
 have he':=mul_le_mul_of_nonneg_right hb' he0
 linarith only[hs,hdiff,hmul,he',congrArg (fun a=>(P.card:ℝ)*a) hd]
theorem L83_m30 {P:Fam n} (hp:disj P) (D:Fam n):
  ((inside P∩D).card:ℝ)=∑ U∈P,((pairs U∩D).card:ℝ):=by
 have hd:(P:Set (Block n)).PairwiseDisjoint (fun U=> pairs U∩D):=by
  intro U hU V hV hne
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨h₁,h₂⟩:=mem_powersetCard.mp (mem_inter.mp he).1
  obtain ⟨h₃,_⟩:=mem_powersetCard.mp (mem_inter.mp he').1
  obtain ⟨v,hv⟩:=card_pos.mp (show 0< e.card by omega)
  exact disjoint_left.mp (hp hU hV hne) (h₁ hv) (h₃ hv)
 unfold inside
 rw[biUnion_inter,card_biUnion hd,cast_sum]
theorem L83_m31 (U V:Block n):
  ((pairs U∩pairs V).card:ℝ)=d (U∩V).card:=by
 have he:pairs U∩pairs V=pairs (U∩V):=by
  ext e
  simp only[mem_inter,pairs,mem_powersetCard]
  constructor
  ·rintro ⟨⟨h,hc⟩,h',_⟩
   exact ⟨fun x hx=> mem_inter.mpr ⟨h hx,h' hx⟩,hc⟩
  ·rintro ⟨h,hc⟩
   exact ⟨⟨fun x hx=>(mem_inter.mp (h hx)).1,hc⟩,
    ⟨fun x hx=>(mem_inter.mp (h hx)).2,hc⟩⟩
 rw[he]
 unfold pairs d
 rw[card_powersetCard]
theorem L83_m32 {P Q:Fam n} (hp:disj P) (hq:disj Q):
  Ipair P Q=∑ uv∈P×ˢQ,d (uv.1∩uv.2).card:=by
 unfold Ipair
 rw[L83_m30 hp,sum_product]
 apply sum_congr rfl
 intro U _
 rw[inter_comm,L83_m30 hq]
 apply sum_congr rfl
 intro V _
 rw[inter_comm]
 exact L83_m31 U V
def L83_m33 (P Q:Fam n):=
 ∑ uv∈P×ˢQ,if 2≤(uv.1∩uv.2).card then ((uv.1∩uv.2).card:ℝ) else 0
theorem L83_m34 {P Q:Fam n} {c:ℕ} (hp:disj P) (hq:disj Q)
  (hb:∀ U∈P,U.card≤ c):
  Ipair P Q≤ c*(L83_m33 P Q):=by
 rw[L83_m32 hp hq,L83_m33,mul_sum]
 apply sum_le_sum
 intro uv huv
 let j:=(uv.1∩uv.2).card
 have hj:j≤ c:=(card_le_card inter_subset_left).trans
  (hb uv.1 (mem_product.mp huv).1)
 change d j≤ c*(if 2≤ j then (j:ℝ) else 0)
 by_cases he:2≤ j
 ·rw[if_pos he]
  have h₂:j.choose 2≤ c*j:=by
   rw[choose_two_right]
   exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hj (Nat.sub_le _ _))
  unfold d
  exact_mod_cast h₂
 ·rw[if_neg he,mul_zero,d,choose_eq_zero_of_lt (lt_of_not_ge he),cast_zero]
theorem L83_m35 {α:Type} [DecidableEq α] (U:Finset α)
  (w:Finset α→ℝ) (k:ℕ):
  (∑ S∈U.powersetCard k,∑ x∈U \ S,w (insert x S)) =
   ((k+1:ℕ):ℝ)*∑ S∈U.powersetCard (k+1),w S:=by
 let A:=((U.powersetCard k)×ˢU).filter fun p=> p.2∉p.1
 let B:=((U.powersetCard (k+1))×ˢU).filter fun p=> p.2∈p.1
 have ha (p:Finset α × α):p∈A↔p.1∈U.powersetCard k∧p.2∈U \ p.1:=by
  simp only[A,mem_filter,mem_product,Finset.mem_sdiff,and_assoc]
 have hb (p:Finset α × α):p∈B↔p.1∈U.powersetCard (k+1)∧p.2∈p.1:=by
  simp only[B,mem_filter,mem_product,mem_powersetCard]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.1.1 h.2⟩,h.2⟩⟩
 calc
  _=∑ p∈A,w (insert p.2 p.1):=
   (sum_finset_product A _ (fun S=>U \ S) ha).symm
  _=∑ p∈B,w p.1:=by
   refine sum_bij' (fun p _=>(insert p.2 p.1,p.2))
    (fun p _=>(p.1.erase p.2,p.2)) ?_ ?_ ?_ ?_ (fun _ _=> rfl)
   ·intro p hp
    obtain ⟨h,h'⟩:=(ha p).mp hp
    obtain ⟨hU,hk⟩:=mem_powersetCard.mp h
    obtain ⟨hx,hn⟩:=mem_sdiff.mp h'
    apply (hb _).mpr
    exact ⟨mem_powersetCard.mpr
     ⟨insert_subset_iff.mpr ⟨hx,hU⟩,by rw[card_insert_of_notMem hn,hk]⟩,
     mem_insert.mpr (Or.inl rfl)⟩
   ·intro p hp
    obtain ⟨h,hx⟩:=(hb p).mp hp
    obtain ⟨hU,hk⟩:=mem_powersetCard.mp h
    apply (ha _).mpr
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hU,by
     rw[card_erase_of_mem hx,hk]; omega⟩,
     mem_sdiff.mpr ⟨hU hx,notMem_erase _ _⟩⟩
   ·intro p hp
    have hn:=(mem_sdiff.mp ((ha p).mp hp).2).2
    simp only[erase_insert hn]
   ·intro p hp
    simp only[insert_erase ((hb p).mp hp).2]
  _=_:=by
   rw[sum_finset_product B _ (fun S=>S) hb,mul_sum]
   apply sum_congr rfl
   intro S hS
   change (∑ _x∈S,w S)=((k+1:ℕ):ℝ)*w S
   rw[sum_const,nsmul_eq_mul,(mem_powersetCard.mp hS).2]
theorem L83_m36 {α:Type} [DecidableEq α] (U:Finset α) (w:Finset α→ℝ)
  {t:ℝ} (ht:0≤ t) (hw:0≤ w ∅)
  (step:∀ S⊆U,(∑ x∈U \ S,w (insert x S))≤ t*w S):
  (∑ S∈U.powerset,w S)≤ exp t*w ∅:=by
 have hk (k:ℕ):(∑ S∈U.powersetCard k,w S)≤ t^k/k.factorial*w ∅:=by
  induction k with
  | zero=>
   have he:U.powersetCard 0={∅}:=by
    ext S
    simp
   simp [he]
  | succ k ih=>
   have h:=sum_le_sum (s:=U.powersetCard k)
    (fun S hs=> step S (mem_powersetCard.mp hs).1)
   rw[L83_m35,←mul_sum] at h
   apply le_of_mul_le_mul_left _ (by positivity:(0:ℝ)<(↑(k+1:ℕ):ℝ))
   refine h.trans ((mul_le_mul_of_nonneg_left ih ht).trans (le_of_eq ?_))
   rw[pow_succ,factorial_succ,cast_mul]
   field_simp
 have hmap (S:Finset α) (hs:S∈U.powerset):S.card∈range (U.card+1):=
  mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hs)))
 rw[←sum_fiberwise_of_maps_to (g:=fun S:Finset α=>S.card) hmap w]
 calc
  _≤∑ k∈range (U.card+1),t^k/k.factorial*w ∅:=by
   apply sum_le_sum
   intro k _
   have he:(U.powerset.filter fun S=>S.card=k)=U.powersetCard k:=by
    ext S
    simp only[mem_filter,mem_powerset,mem_powersetCard]
   rw[he]
   exact hk k
  _≤_:=by
   rw[←sum_mul]
   exact mul_le_mul_of_nonneg_right (sum_le_exp_of_nonneg ht _) hw
theorem L83_m37 {α β:Type} [DecidableEq α] (U:Finset α) (T:Finset β)
  (cells:β→Finset α) (a:α→ℝ) (μ:β→ℝ)
  (hU:∀ x∈T,cells x⊆U):
  (∑ x∈T,μ x*∏ i∈cells x,(1+a i)) =
   ∑ S∈U.powerset,(∏ i∈S,a i)*(∑ x∈T with S⊆cells x,μ x):=by
 simp only[sum_filter,mul_sum]
 rw[sum_comm (s:=U.powerset)]
 apply sum_congr rfl
 intro x hx
 have he:(U.powerset.filter fun S=>S⊆cells x)=(cells x).powerset:=by
  ext S
  simp only[mem_filter,mem_powerset]
  exact ⟨fun h=> h.2,fun h=>⟨h.trans (hU x hx),h⟩⟩
 rw[prod_one_add]
 calc
  _=∑ S∈U.powerset with S⊆cells x,(∏ i∈S,a i)*μ x:=by
   rw[he,←sum_mul,mul_comm]
  _=_:=by
   rw[sum_filter]
   apply sum_congr rfl
   intro S _
   split <;> simp
theorem L83_m38 {α β:Type} [DecidableEq α] (U:Finset α) (T:Finset β)
  (cells:β→Finset α) (a:α→ℝ) (μ:β→ℝ)
  (hU:∀ x∈T,cells x⊆U)
  (w:Finset α→ℝ) (t:ℝ) (ht:0≤ t) (hw:0≤ w ∅)
  (step:∀ S⊆U,(∑ i∈U \ S,w (insert i S))≤ t*w S)
  (joint:∀ S⊆U,
   (∏ i∈S,a i)*(∑ x∈T with S⊆cells x,μ x)≤ w S):
  (∑ x∈T,μ x*∏ i∈cells x,(1+a i))≤ exp t*w ∅:=by
 rw[L83_m37 U T cells a μ hU]
 exact (sum_le_sum fun S hs=> joint S (mem_powerset.mp hs)).trans
  (L83_m36 U w ht hw step)
theorem L83_m39 {P:Fam n} (hp:disj P) {U V:Block n} (hu:U∈P) (hv:V∈P)
  {x:Fin n} (hx:x∈U) (hy:x∈V):U=V:=by
 by_contra h
 exact disjoint_left.mp (hp hu hv h) hx hy
def L83_m40 (P Q:Fam n):=
 ((P×ˢQ).filter fun uv=>2≤(uv.1∩uv.2).card).image (fun uv=> uv.1∩uv.2)
theorem L83_m41 {P Q:Fam n} (hp:disj P) (hq:disj Q):
 let f:=fun p:Block n × Block n=> p.1∩p.2
 let A:=(P×ˢQ).filter fun uv=>2≤(f uv).card
 Set.InjOn f (A:Set _):=by
 intro f A u hu v hv he
 obtain ⟨hu',hc⟩:=mem_filter.mp hu
 obtain ⟨hv',_⟩:=mem_filter.mp hv
 obtain ⟨x,hx⟩:=card_pos.mp (show 0<(f u).card by omega)
 have hy:x∈f v:=he ▸ hx
 obtain ⟨h₁,h₂⟩:=mem_inter.mp hx
 obtain ⟨h₃,h₄⟩:=mem_inter.mp hy
 obtain ⟨hu₁,hu₂⟩:=mem_product.mp hu'
 obtain ⟨hv₁,hv₂⟩:=mem_product.mp hv'
 exact Prod.ext (L83_m39 hp hu₁ hv₁ h₁ h₃) (L83_m39 hq hu₂ hv₂ h₂ h₄)
theorem L83_m42 {P Q:Fam n} (hp:disj P) (hq:disj Q) (a t:ℝ):
  let C:=L83_m40 P Q
  let R:=L83_m33 P Q
  exp (Ipair P Q*a+t*R) =
   ∏ U∈C,(1+(exp (d U.card*a+t*U.card)-1)):=by
 let f:=fun uv:Block n × Block n=> uv.1∩uv.2
 let A:=(P×ˢQ).filter fun uv=>2≤(f uv).card
 have hf:=L83_m41 hp hq
 have hi:Ipair P Q=∑ uv∈A,d (f uv).card:=by
  rw[L83_m32 hp hq]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro uv h h'
  have hj:¬ 2≤(f uv).card:=fun he=> h' (mem_filter.mpr ⟨h,he⟩)
  change d (f uv).card=0
  rw[d,choose_eq_zero_of_lt (lt_of_not_ge hj),cast_zero]
 dsimp only
 rw[L83_m33,←sum_filter,hi]
 have he:(∑ U∈A.image f,(d U.card*a+t*U.card)) =
   (∑ uv∈A,d (f uv).card)*a+t*∑ uv∈A,((f uv).card:ℝ):=by
  rw[sum_image hf,sum_add_distrib,sum_mul,mul_sum]
 change exp ((∑ uv∈A,d (f uv).card)*a +
  t*∑ uv∈A,((f uv).card:ℝ))=_
 rw[←he,exp_sum]
 apply prod_congr rfl
 intro i _
 rw[add_comm (1:ℝ),sub_add_cancel]
theorem L83_m43 {P:Fam n} (hp:disj P) (T:Finset (Fam n))
  (hq:∀ Q∈T,disj Q) (μ:Fam n→ℝ) (a t:ℝ)
  (w:Fam n→ℝ) (u:ℝ) (hu:0≤ u) (hw:0≤ w ∅)
  (step:∀ S:Fam n,(∑ i∈univ \ S,w (insert i S))≤ u*w S)
  (joint:∀ S:Fam n,
   (∏ i∈S,(exp (d i.card*a+t*i.card)-1)) *
   (∑ Q∈T with S⊆L83_m40 P Q,μ Q)≤ w S):
  (∑ Q∈T,μ Q*exp (Ipair P Q*a+t *
   (L83_m33 P Q)))≤ exp u*w ∅:=by
 let C:=L83_m40 P
 let A:=fun i:Block n=> exp (d i.card*a+t*i.card)-1
 refine le_trans (le_of_eq ?_) (L83_m38 univ T C A μ
  (fun _ _=> subset_univ _) w u hu hw (fun S _=> step S) (fun S _=> joint S))
 apply sum_congr rfl
 intro Q hQ
 exact congrArg (fun x=>μ Q*x) (L83_m42 hp (hq Q hQ) a t)
theorem L83_m44 {P:Fam n} (hp:admB b H P)
  (hθ:(d b-1)*theta n b≤1):
  partWeight b H P≤ exp (powN n (55/100)):=by
 have hpen (e:Block n):0≤ penalty b H e:=by
  have hh:0≤ localTheta b H e:=by
   apply sum_nonneg
   intro U _
   unfold fair pwr
   positivity
  exact add_nonneg (mul_nonneg hh (sub_nonneg.mpr hθ))
   (div_nonneg (sq_nonneg _) zero_le_two)
 rw[partWeight,if_pos hp.1]
 calc
  _≤∏ e∈inside P,exp (if e∈inside H then (1:ℝ) else 0):=by
   apply Finset.prod_le_prod
   ·intro e _
    split <;> positivity
   intro e _
   split
   ·linarith only[exp_one_gt_d9]
   ·exact exp_le_exp.mpr (by linarith only[hpen e])
  _=exp (Ipair H P):=by
   rw[←exp_sum,←sum_filter,sum_const,nsmul_eq_mul,
    mul_one,filter_mem_eq_inter,inter_comm]
   rfl
  _≤_:=exp_le_exp.mpr hp.2.1
theorem L83_m45 (ha:Normal b H M K r) {X:Fam n}
  (hX:X∈retained b k y H M K):
  let R:=leftV X
  let A:=shapes R K (b-1) r
  let C:=edgesIn (b-1) r/d M*powN n (109/100)+powN n (7/100)
  (A.card:ℝ)*exp (-C)≤∑ Q∈A,partWeight b H Q:=by
 intro R A C
 obtain ⟨hch,hm,_⟩:=mem_filter.mp hX
 have hg:=(mem_filter.mp hch).2
 obtain ⟨hp,hl⟩:=ha R hm
 have ha':0≤ edgesIn (b-1) r/d M:=div_nonneg
  (sum_nonneg fun j _=> mul_nonneg (cast_nonneg _) (cast_nonneg _))
  (cast_nonneg _)
 have hu:=mul_le_mul_of_nonneg_left hg.1 ha'
 have he:-C≤ log (normalizer b H K r R):=by
  refine le_trans ?_ hl
  unfold C R
  linarith only[hu]
 have hh:=(le_log_iff_exp_le hp).mp he
 change exp (-C)≤(∑ Q∈A,partWeight b H Q)/A.card at hh
 have hc:(0:ℝ)<A.card:=by
  have h0:(A.card:ℝ)≠0:=by
   intro he
   rw[he,div_zero] at hh
   exact (exp_pos _).not_ge hh
  exact lt_of_le_of_ne (cast_nonneg _) (Ne.symm h0)
 rw[mul_comm]
 exact (le_div_iff₀ hc).mp hh
theorem L83_m46 {P X:Fam n} (ha:Normal b H M K r)
  (hX:X∈retained b k y H M K) (hd:disj P)
  (hsize:∀ U∈P,U.card≤ b-1) (hθ:(d b-1)*theta n b≤1)
  (B:Fam n→ℝ) (D:ℝ)
  (hcnt:
   let A:=shapes (leftV X) K (b-1) r
   let C:=edgesIn (b-1) r/d M*powN n (109/100)+powN n (7/100)
   let t:=log 2+powN n (-45/100)
   let s:=powN n (-1/100)
   ((A.filter fun Q=>B Q<D-s).card:ℝ) *
    exp (powN n (55/100)+(((b-1:ℕ):ℝ)*powN n (23/100)*t+D)+C) ≤
     s*A.card):
  let A:=shapes (leftV X) K (b-1) r
  let t:=log 2+powN n (-45/100)
  let s:=powN n (-1/100)
  let small:=fun Q:Fam n=>
   (L83_m33 P Q)≤ powN n (23/100)
  (∑ Q∈A.filter (admB b H) with small Q∧B Q<D-s,
   partWeight b H Q*exp (Ipair P Q*t+D)) ≤
    s*(∑ Q∈A,partWeight b H Q):=by
 intro A t s small
 let C:=edgesIn (b-1) r/d M*powN n (109/100)+powN n (7/100)
 let F:=A.filter fun Q=>B Q<D-s
 let E:=(A.filter (admB b H)).filter fun Q=> small Q∧B Q<D-s
 let J:=powN n (55/100)+(((b-1:ℕ):ℝ)*powN n (23/100)*t+D)
 have ht:0≤ t:=add_nonneg L83_m11.le
  (rpow_nonneg (cast_nonneg _) _)
 have hs:0≤ s:=rpow_nonneg (cast_nonneg _) _
 have hsub:E⊆F:=by
  intro Q hQ
  obtain ⟨hu,_,hv⟩:=mem_filter.mp hQ
  exact mem_filter.mpr ⟨(mem_filter.mp hu).1,hv⟩
 have hj:(F.card:ℝ)*exp (J+C)≤ s*A.card:=hcnt
 calc
  _≤∑ _Q∈E,exp J:=by
   apply sum_le_sum
   intro Q hQ
   obtain ⟨hu,hsm,_⟩:=mem_filter.mp hQ
   obtain ⟨hv,hw⟩:=mem_filter.mp hu
   have hq:=(L83_m24 hv).1
   have hi:=(L83_m34 hd hq hsize).trans (mul_le_mul_of_nonneg_left hsm
    (cast_nonneg _))
   unfold J
   rw[exp_add (powN n (55/100))]
   exact mul_le_mul (L83_m44 hw hθ) (exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_right hi ht) le_rfl))
    (exp_pos _).le (exp_pos _).le
  _≤(F.card:ℝ)*exp J:=by
   rw[sum_const,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right (cast_le.mpr (card_le_card hsub))
    (exp_pos _).le
  _=(F.card:ℝ)*exp (J+C)*exp (-C):=by
   rw[mul_assoc,←exp_add,show J+C+-C=J by rw[←sub_eq_add_neg,add_sub_cancel_right]]
  _≤ s*A.card*exp (-C):=mul_le_mul_of_nonneg_right hj (exp_pos _).le
  _≤_:=by
   rw[mul_assoc]
   exact mul_le_mul_of_nonneg_left (L83_m45 ha hX) hs
theorem L83_m47 (cat:Catalog n) (u:Batch n b k y H M K r)
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  (t:ℝ) (ht:t=1∨t=-1):
  (∑ U∈P,exp (t*((U.card:ℝ)-M/(K:ℝ)))) ≤
   K*exp (3/4)+(L n)^4*exp (10*sqrt (L n)):=by
 obtain ⟨hz,hg,_⟩:=cat M K (b-1) u.params
 have hs:Saddle M K (b-1) (zeta M K (b-1)):=Classical.epsilon_spec hz.exists
 exact L83_m27 hp u.prof.1 hg hs.1.le t ht
theorem L83_m48 (cat:Catalog n) (u:Batch n b k y H M K r)
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  (hv:V⊆P) (z:ℝ) (hl:1/50≤ z) (hu:z≤31/50):
  (∑ U∈V,((U.card:ℝ)-M/(K:ℝ)))≤K*(z*(3/4-log z)) +
   (L n)^4*exp (10*sqrt (L n))+4*|((P \ V).card:ℝ)-K*z|:=by
 have hx:=L83_m28 hp hr u.params.2.2.1
 have hm:=L83_m47 cat u hp (-1) (Or.inr rfl)
 simp only[neg_one_mul] at hm
 have hk:=(L83_m24 hp).2.2.1
 have ht:=L83_m29 hv (fun U=>(U.card:ℝ)-M/(K:ℝ)) hx z
  ((L n)^4*exp (10*sqrt (L n))) (by positivity) hl hu
  (by rw[hk]; exact hm)
 rw[hk] at ht
 exact ht
theorem L83_m49 (cat:Catalog n) (u:Batch n b k y H M K r)
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hv:V⊆P):
  (∑ U∈V,((U.card:ℝ)-M/(K:ℝ))^2) ≤
   4*(K*exp (3/4)+(L n)^4*exp (10*sqrt (L n))):=by
 let X:=fun U:Block n=>(U.card:ℝ)-M/(K:ℝ)
 have hx (x:ℝ):x^2≤2*(exp x+exp (-x)):=by
  rcases le_total 0 x with h|h
  ·have ht:=pow_div_factorial_le_exp x h 2
   norm_num [Nat.factorial] at ht
   linarith only[ht,exp_pos (-x)]
  ·have ht:=pow_div_factorial_le_exp (-x) (by linarith) 2
   norm_num [Nat.factorial] at ht
   linarith only[ht,exp_pos x]
 have h₁:=L83_m47 cat u hp 1 (Or.inl rfl)
 have h₂:=L83_m47 cat u hp (-1) (Or.inr rfl)
 simp only[one_mul] at h₁
 simp only[neg_one_mul] at h₂
 calc
  _≤∑ U∈P,(X U)^2:=
   sum_le_sum_of_subset_of_nonneg hv (fun _ _ _=> sq_nonneg _)
  _≤∑ U∈P,2*(exp (X U)+exp (-(X U))):=
   sum_le_sum fun U _=> hx (X U)
  _≤_:=by
   rw[←mul_sum,sum_add_distrib]
   unfold X
   linarith only[h₁,h₂]
include hn in
theorem L83_m50:
  100000000000000000000≤L n∧L n≤2*log n ∧
  log (L n)≤L n/10000000000∧1000*sqrt (L n)≤L n:=by
 obtain ⟨_,hL,hL'⟩:=L83_m13 hn
 refine ⟨hL,hL',?_,?_⟩
 ·have hx:=log_le_self (show (0:ℝ)≤10 by norm_num)
  have h1:=log_le_self (show 0≤L n/100000000000 by linarith)
  rw[log_div (by linarith only[hL]) (by norm_num),
   show (100000000000:ℝ)=10^11 by norm_num,log_pow] at h1
  norm_num at h1
  linarith only[hL,hx,h1]
 ·have h1:=sq_sqrt (show 0≤L n by linarith)
  nlinarith only[hL,h1,sq_nonneg (sqrt (L n)-1000)]
include hn in
theorem L83_m51:
  4≤L n∧L n≤2*log n∧log (L n)≤ log n/10000 ∧
  500000*log n≤(n:ℝ):=by
 obtain ⟨⟨hp,hl⟩,hL,hL'⟩:=L83_m13 hn
 refine ⟨by linarith only[hL],hL',?_,?_⟩
 ·linarith only[hl,hL',(L83_m50 hn).2.2.1]
 ·have h1:=(L83_m14 hn).1.trans (L83_m15 hn (by norm_num:(1:ℝ)/1000≤1))
  rw[powN,rpow_one] at h1
  linarith only[hl,h1,sq_nonneg (log n-500)]
theorem L83_m52:log 4=2*log 2:=by
 rw[show (4:ℝ)=2^2 by norm_num,log_pow]
 norm_num
include hn in
theorem L83_m53:
  log n≤L n∧14/10*log n≤L n:=by
 have hL:0≤L n:=le_trans (by positivity) (L83_m51 hn).1
 have h2:=mul_le_mul_of_nonneg_left log_two_lt_d9.le hL
 rw[L83_m12] at h2
 constructor <;> linarith only[h2,hL]
include hn h in
theorem L83_m54:
  log n≤(b:ℝ)∧(b:ℝ)≤2*L n∧2*L n-b≤ log n/2000 ∧
  0≤ log (2*L n)-log b∧log (2*L n)-log b≤3/10000:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨hL,hL',hlog,_⟩:=L83_m51 hn
 have he:L n*log 2=log n:=L83_m12 n
 have h4:=L83_m52
 have h5:4≤2*log (L n)/log 2:=by
  apply (le_div_iff₀ L83_m11).mpr
  linarith only[h4,log_le_log (by positivity) hL]
 have h6:2*log (L n)/log 2≤ log n/2500:=by
  apply (div_le_iff₀ L83_m11).mpr
  linarith only[hl,hlog,mul_le_mul_of_nonneg_left log_two_gt_d9.le
   (by linarith:0≤ log n)]
 have h7:=(L83_m53 hn).1
 have hh:=abs_le.mp h.1
 unfold g at hh
 have hx:2*L n-b≤ log n/2000:=by linarith
 have hb:(b:ℝ)≤2*L n:=by linarith
 have hb':0<(b:ℝ):=by linarith
 have h2:0<2*L n:=by linarith
 have hu:=log_le_sub_one_of_pos (div_pos h2 hb')
 rw[log_div h2.ne' hb'.ne'] at hu
 have hv:2*L n/(b:ℝ)≤1+3/10000:=by
  apply (div_le_iff₀ hb').mpr
  linarith only[h7,hx,hl]
 exact ⟨by linarith,hb,hx,sub_nonneg.mpr (log_le_log hb' hb),by linarith⟩
theorem L83_m55 {m:ℕ} (hm:4≤ m):(m:ℝ)^2≤4*d m:=by
 have hq:m*m≤4*(m.choose 2):=by
  rw[choose_two_right,Nat.mul_sub_left_distrib,mul_one]
  have hh:=Nat.mul_le_mul_right m hm
  omega
 unfold d
 rw[sq]
 exact_mod_cast hq
include hn h in
theorem L83_m56:
  (b:ℝ)≤5*log n∧0< d n∧(n:ℝ)^2≤4*d n:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hn':=log_le_sub_one_of_pos hp
 have hb:=(L83_m54 hn h).2.1
 have hL:=(L83_m51 hn).2.1
 have hm:4≤ n:=by exact_mod_cast (show (4:ℝ)≤ n by linarith)
 have hq':=L83_m55 hm
 exact ⟨by linarith,by linarith only[pow_pos hp 2,hq'],hq'⟩
theorem L83_m57 (j:ℕ):d j≤(j:ℝ)^2:=by
 unfold d
 exact_mod_cast choose_le_pow j 2
include hn h in
theorem L83_m58:
  12*d b≤ powN n (1/1000):=by
 have h1:=L83_m57 b
 have h2:=pow_le_pow_left₀ (cast_nonneg _) (L83_m56 hn h).1 2
 linarith only[h1,h2,(L83_m14 hn).1,sq_nonneg (log n)]
include hn in
theorem L83_m59 (x y:ℝ):
  powN n x*powN n y=powN n (x+y):=
 (rpow_add (L83_m13 hn).1.1 x y).symm
include hn h in
theorem L83_m60:
  4*(d b)^2≤ powN n (1-y):=by
 have hh:=pow_le_pow_left₀ (by unfold d; positivity:0≤12*d b) (L83_m58 hn h) 2
 rw[sq (powN _ _),L83_m59 hn] at hh
 exact le_trans (by linarith only[hh,sq_nonneg (d b)]:4*(d b)^2≤ powN n (1/1000+1/1000))
  (L83_m15 hn (by linarith only[h.2.2.2]))
include hn h in
theorem L83_m61:
  (d b-1)*theta n b≤1:=by
 obtain ⟨hp,_⟩:=(L83_m16 hn).1
 obtain ⟨_,hd,he⟩:=L83_m56 hn h
 have hnub:0≤ nu n b:=by unfold nu; positivity
 have h1:=mul_le_mul_of_nonneg_right (L83_m60 hn h) hnub
 have h2:powN n (1-y)*nu n b=(n:ℝ)^2:=by
  rw[h.2.1]
  unfold powN
  rw[←rpow_add hp,show (1:ℝ)-y+(1+y)=2 by ring,rpow_two]
 rw[h2] at h1
 unfold theta
 rw[←mul_div_assoc]
 apply (div_le_iff₀ hd).mpr
 have hh:=mul_nonneg hnub (show 0≤ d b from cast_nonneg _)
 linarith only[hh,he,h1]
theorem L83_m62 {P:Fam n} (hp:disj P) (T:Finset (Fam n))
  (hq:∀ Q∈T,disj Q) (μ:Fam n→ℝ) (a A s W:ℝ)
  (hs:0≤A+s/2)
  (h:
   ∃ w:Fam n→ℝ,0≤ w ∅∧w ∅≤ exp (s/2)*W ∧
    (∀ S:Fam n,(∑ i∈univ \ S,w (insert i S))≤(A+s/2)*w S) ∧
    ∀ S:Fam n,(∏ i∈S,(exp (d i.card*a)-1)) *
     (∑ Q∈T with S⊆L83_m40 P Q,μ Q)≤ w S):
  (∑ Q∈T,μ Q*exp (Ipair P Q*a))≤ exp (A+s)*W:=by
 obtain ⟨w,hw,h0,hstep,hjoint⟩:=h
 have hb:=L83_m43 hp T hq μ a 0 w (A+s/2) hs hw hstep (by
  simpa only [zero_mul,add_zero] using hjoint)
 simp only[zero_mul,add_zero] at hb
 refine hb.trans ((mul_le_mul_of_nonneg_left h0 (exp_pos _).le).trans (le_of_eq ?_))
 rw[←mul_assoc,←exp_add,add_assoc,add_halves]
theorem L83_m63 {P:Fam n} (hp:disj P) (T:Finset (Fam n))
  (hq:∀ Q∈T,disj Q) (μ:Fam n→ℝ) (hm:∀ Q∈T,0≤μ Q)
  (a D s W t R₀ u:ℝ) (_hW:0≤W) (ht:0≤ t) (hu:0≤ u)
  (hr:∀ Q∈T,R₀≤L83_m33 P Q)
  (he:exp (D-t*R₀+u)≤ s)
  (h:
   ∃ w:Fam n→ℝ,0≤ w ∅∧w ∅≤W ∧
    (∀ S:Fam n,(∑ i∈univ \ S,w (insert i S))≤ u*w S) ∧
    ∀ S:Fam n,(∏ i∈S,(exp (d i.card*a+t*i.card)-1)) *
     (∑ Q∈T with S⊆L83_m40 P Q,μ Q)≤ w S):
  (∑ Q∈T,μ Q*exp (Ipair P Q*a+D))≤ s*W:=by
 obtain ⟨w,hw,h0,hstep,hjoint⟩:=h
 have hb:=L83_m43 hp T hq μ a t w u hu hw hstep hjoint
 let R:=L83_m33 P
 calc
  _≤ exp (D-t*R₀)*∑ Q∈T,μ Q*exp (Ipair P Q*a+t*R Q):=by
   rw[mul_sum]
   apply sum_le_sum
   intro Q hQ
   rw[mul_left_comm (exp _),←exp_add]
   apply mul_le_mul_of_nonneg_left _ (hm Q hQ)
   apply exp_le_exp.mpr
   have hh:R₀≤R Q:=hr Q hQ
   linarith only[mul_le_mul_of_nonneg_left hh ht]
  _≤ exp (D-t*R₀)*(exp u*w ∅):=
   mul_le_mul_of_nonneg_left hb (exp_pos _).le
  _≤_:=by
   rw[←mul_assoc,←exp_add]
   exact mul_le_mul he h0 hw ((exp_pos _).le.trans he)
include hn h in
theorem L83_m64:
  1≤ b∧((b-1:ℕ):ℝ)≤2*L n ∧
  powN n (2-5/10000)≤(2:ℝ)^(b-1):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨h₁,h₂,h₃,_⟩:=L83_m54 hn h
 have he:=L83_m12 n
 have hb:1≤ b:=by exact_mod_cast (show (1:ℝ)≤ b by linarith)
 have ht:2*L n-log n/2000-1≤((b-1:ℕ):ℝ):=by
  rw[cast_sub hb,cast_one]
  linarith only[h₃]
 refine ⟨hb,(cast_le.mpr (Nat.sub_le b 1)).trans h₂,?_⟩
 unfold powN
 rw[rpow_def_of_pos hp,←exp_log (by positivity:(0:ℝ)<2^(b-1)),
  log_pow,exp_le_exp]
 have ha:=mul_le_mul_of_nonneg_right ht L83_m11.le
 have hx:=mul_le_mul_of_nonneg_left log_two_lt_d9.le (by linarith:0≤ log n)
 linarith only[ha,hx,he,hl,log_two_lt_d9]
theorem L83_m65 (_hm:margin y) (u:Batch n b k y H M K r):
  (1-pad y)*n≤(M:ℝ):=by
 obtain ⟨X,hX⟩:=u.ne
 obtain ⟨hch,hM,_⟩:=mem_filter.mp hX
 have hpk:=(mem_filter.mp hch).1
 have hpad:=(mem_filter.mp hpk).2.2
 unfold leftV at hM
 rw[card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hM
 have hb:(unionV X).card≤ n:=by
  simpa using card_le_card (subset_univ (unionV X))
 rw[←hM,cast_sub hb]
 linarith
include hn h hm u in
theorem L83_m66:
  powN n (-lam y-1/10000)≤(((M:ℝ)-(b-1:ℕ))/n)^(b-1):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨_,hl',_,hL⟩:=L83_m51 hn
 obtain ⟨_,hc,_⟩:=L83_m64 hn h
 have hM:=L83_m65 hm u
 have hb:0≤(pad y):=by unfold pad; linarith only[hm.1]
 have hu:=hm.2.1
 let c:=b-1
 let x:=((M:ℝ)-(c:ℝ))/n
 have hx:1-pad y-1/100000≤ x:=by
  apply (le_div_iff₀ hp).mpr
  unfold c
  linarith
 have hx':0< x:=by linarith
 have hp':0<1-pad y:=by linarith
 have ho:=log_le_sub_one_of_pos (div_pos hp' hx')
 rw[log_div hp'.ne' hx'.ne'] at ho
 have hhi:(1-pad y)/x≤1+1/50000:=by
  apply (div_le_iff₀ hx').mpr
  linarith
 have hlog:log (1-pad y)-1/50000≤ log x:=by linarith
 have hlog':=log_nonpos hp'.le (by linarith)
 have hh:=mul_le_mul_of_nonneg_left hlog (cast_nonneg (α:=ℝ) c)
 have hh':=mul_le_mul_of_nonpos_right hc hlog'
 have h0:0< log 2:=L83_m11
 have hlam:=mul_le_mul_of_nonneg_right ((div_lt_iff₀ h0).mp hm.2.2.1).le
  (show 0≤L n by unfold L; exact div_nonneg (by linarith) h0.le)
 have hlam':-(2*log (1-pad y))*L n≤ lam y*log n:=by
  have he:L n*log 2=log n:=L83_m12 n
  rw[←he]
  linarith only[hlam]
 change powN n _≤ x^c
 unfold powN
 rw[rpow_def_of_pos hp,←exp_log (pow_pos hx' c),log_pow,exp_le_exp]
 unfold c at hh ⊢
 linarith only[hh,hh',hlam',hc,hl',hl]
theorem L83_m67 {c:ℕ} (hr:Rounded n M K c r) (hc:1≤ c):
  edgesIn c r≤ c*(M:ℝ)∧(r c:ℝ)≤M:=by
 have ht:(∑ i∈Icc 1 c,(i:ℝ)*r i)=M:=by exact_mod_cast hr.2.1
 constructor
 ·rw[←ht,mul_sum]
  unfold edgesIn
  apply sum_le_sum
  intro i hi
  have hd:i.choose 2≤ c*i:=by
   rw[choose_two_right]
   exact (Nat.div_le_self _ _).trans
    (Nat.mul_le_mul (mem_Icc.mp hi).2 (Nat.sub_le _ _))
  have hh:d i≤(c:ℝ)*i:=by unfold d; exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_left hh (cast_nonneg (α:=ℝ) (r i))).trans (le_of_eq (by ac_rfl))
 ·have hsub:({c}:Finset ℕ)⊆Icc 1 c:=
   singleton_subset_iff.mpr (mem_Icc.mpr ⟨hc,le_rfl⟩)
  have hu:(∑ i∈({c}:Finset ℕ),(i:ℝ)*r i)≤M:=
   (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=> by positivity)).trans ht.le
  simp only[sum_singleton] at hu
  have he:(1:ℝ)≤ c:=by exact_mod_cast hc
  have h1:=mul_le_mul_of_nonneg_right he (cast_nonneg (α:=ℝ) (r c))
  simpa only [one_mul] using h1.trans hu
theorem L83_m68 (u:Batch n b k y H M K r):(85:ℝ)*n≤100*M:=by
 exact_mod_cast u.params.1
include hn u in
theorem L83_m69:
  (0:ℝ)<M:=by
 linarith only[(L83_m16 hn).1.1,L83_m68 u]
include hn u in
theorem L83_m70:
  (M:ℝ)^2≤4*d M∧0< d M∧1≤ b-1:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have h1:=log_le_sub_one_of_pos hp
 have h2:=L83_m68 u
 have h3:4≤M:=by exact_mod_cast (show (4:ℝ)≤M by linarith)
 have he:=L83_m55 h3
 have hm:(0:ℝ)<M:=L83_m69 hn u
 have hc:=u.params.2.2.2.2.1
 have hk:=div_nonneg (cast_nonneg (α:=ℝ) M) (cast_nonneg (α:=ℝ) K)
 exact ⟨he,by linarith only[pow_pos hm 2,he],by
  exact_mod_cast (show (1:ℝ)≤((b-1:ℕ):ℝ) by linarith only[hc,hk])⟩
include hn h u in
theorem L83_m71
  {l:ℕ} (hl:l≤M):
  (edgesIn (b-1) r/d M)^2*d l≤ powN n (18/100):=by
 let c:=b-1
 let f:=edgesIn c r
 obtain ⟨hm,hd,hc⟩:=L83_m70 hn u
 have he:f≤ c*(M:ℝ):=(L83_m67 u.prof.1 hc).1
 have hf:0≤ f:=sum_nonneg (fun _ _=>
  mul_nonneg (cast_nonneg _) (cast_nonneg _))
 have h₁:d l≤ d M:=cast_le.mpr (choose_le_choose 2 hl)
 have h₂:=pow_le_pow_left₀ hf he 2
 have h₃:=mul_le_mul_of_nonneg_left hm (sq_nonneg (c:ℝ))
 obtain ⟨hp,hlog⟩:=(L83_m16 hn).1
 have ht:=(L83_m64 hn h).2.1.trans (mul_le_mul_of_nonneg_left
  (L83_m51 hn).2.1 (zero_le_two:(0:ℝ)≤2))
 calc
  _≤(f/d M)^2*d M:=mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  _=f^2/d M:=by field_simp
  _≤4*(c:ℝ)^2:=by
   apply (div_le_iff₀ hd).mpr
   linarith only[h₂,h₃]
  _≤4*(2*(2*log n))^2:=
   mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cast_nonneg _) ht 2) (by norm_num)
  _≤ powN n (1/1000):=by
   have hx:=(L83_m14 hn).1
   linarith only[hx,sq_nonneg (log n)]
  _≤_:=L83_m15 hn (by norm_num)
theorem L83_m72 (n:ℕ) (x:ℝ):0≤ powN n x:=
 rpow_nonneg (cast_nonneg _) _
include hn u in
theorem L83_m73
  (hV:powN n (182/100)≤ nu M (b-1)) {l:ℕ} (hl:l≤M):
  (if y≤46/100 then (r (b-1):ℝ)/nu M (b-1) else 0)^2*nu l (b-1) ≤
   powN n (18/100):=by
 let c:=b-1
 let V:=nu M c
 let B:=(r c:ℝ)
 have hp:=(L83_m16 hn).1.1
 have hv:0<V:=(rpow_pos_of_pos hp _).trans_le hV
 have hb:B≤ n:=(L83_m67 u.prof.1 (L83_m70 hn u).2.2).2.trans
  (cast_le.mpr u.params.2.1)
 have hh:nu l c≤V:=mul_le_mul_of_nonneg_right
  (cast_le.mpr (choose_le_choose c hl)) (by positivity)
 have ht:0≤ powN n (18/100):=L83_m72 _ _
 split
 ·calc
   _≤(B/V)^2*V:=mul_le_mul_of_nonneg_left hh (sq_nonneg _)
   _=B^2/V:=by field_simp
   _≤_:=by
    apply (div_le_iff₀ hv).mpr
    refine (pow_le_pow_left₀ (cast_nonneg _) hb 2).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hV ht)
    unfold powN
    rw[←rpow_add hp,show (18:ℝ)/100+182/100=2 by norm_num,rpow_two]
 ·simpa using ht
include hn in
theorem L83_m74 {x y a:ℝ}
  (h:x+1/1000≤ y) (ha:a≤10000000000):
  a*powN n x≤ powN n y:=by
 have hh:a≤ powN n (1/1000):=by
  linarith only[(L83_m14 hn).2,(L83_m16 hn).1.2,ha]
 refine (mul_le_mul_of_nonneg_right hh (show 0≤ powN n x from rpow_nonneg (cast_nonneg _) _)).trans ?_
 rw[L83_m59 hn,add_comm]
 exact L83_m15 hn h
include hn in
theorem L83_m75 {D:ℝ} (hD:D≤2*powN n (18/100)):
  exp (D-1/100000*powN n (23/100)+powN n (1/5))≤ powN n (-1/100):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have h2:=L83_m15 hn (by norm_num:(18:ℝ)/100≤1/5)
 have h3:=(L83_m14 hn).2.trans (L83_m15 hn (by norm_num:(1:ℝ)/1000≤1/5))
 have h5:400000*powN n (1/5)≤ powN n (23/100):=
  L83_m74 hn (by norm_num) (by norm_num)
 have he:powN n (-1/100)=exp (log n*(-1/100)):=rpow_def_of_pos hp _
 rw[he,exp_le_exp]
 linarith only[hD,h2,h3,h5,hl]
theorem L83_m76 (a j:ℕ):
  (a-j)^j≤ a.choose j*j.factorial∧a.choose j*j.factorial≤ a^j:=by
 rw[mul_comm,←descFactorial_eq_factorial_mul_choose]
 exact ⟨(pow_le_pow_left₀ (Nat.zero_le _) (show a-j≤ a+1-j by omega) j).trans
  (Nat.pow_sub_le_descFactorial a j),descFactorial_le_pow a j⟩
theorem L83_m77 (n c:ℕ):n.choose (c+1)≤ n*n.choose c:=by
 calc
  _=n.choose (c+1)*1:=(mul_one _).symm
  _≤ n.choose (c+1)*(c+1):=Nat.mul_le_mul_left _ (by omega)
  _=n.choose c*(n-c):=choose_succ_right_eq n c
  _≤ n.choose c*n:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  _=_:=mul_comm _ _
theorem L83_m78 {c:ℕ} (hp:0<(n:ℝ)) (hc:c≤M):
  (((M:ℝ)-(c:ℝ))/n)^c*nu n c≤ nu M c:=by
 have h1:=(L83_m76 M c).1
 have h2:=(L83_m76 n c).2
 have h3:(M-c)^c*n.choose c≤ n^c*M.choose c:=by
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos c)
  calc
   _=(M-c)^c*(n.choose c*c.factorial):=by ac_rfl
   _≤(M.choose c*c.factorial)*n^c:=Nat.mul_le_mul h1 h2
   _=_:=by ac_rfl
 have he:(((M:ℝ)-(c:ℝ))/n)^c*(n.choose c:ℝ)≤(M.choose c:ℝ):=by
  rw[div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hp c),mul_comm (M.choose c:ℝ),
   ←cast_sub hc]
  exact_mod_cast h3
 unfold nu
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right he (by positivity)
theorem L83_m79 (n c:ℕ):
  nu n (c+1)*(2:ℝ)^c≤ n*nu n c:=by
 have hchoose:=L83_m77 n c
 have hd:d (c+1)=d c+c:=by
  have he:(c+1).choose 2=c.choose 2+c:=by
   simpa only [choose_one_right,add_comm] using choose_succ_succ c 1
  unfold d
  exact_mod_cast he
 unfold nu
 rw[mul_assoc,←rpow_natCast,←rpow_add (zero_lt_two:(0:ℝ)<2),
  show -d (c+1)+(c:ℝ)=-d c by rw[hd]; ring,←mul_assoc]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast hchoose) (by positivity)
include hn h hm u in
theorem L83_m80:
  powN n (2+y-lam y-6/10000)≤ nu M (b-1):=by
 let c:=b-1
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨_,hL,_,hbig⟩:=L83_m51 hn
 obtain ⟨hb,hc,hpow⟩:=L83_m64 hn h
 have hM:=L83_m68 u
 have hcM:c≤M:=by
  exact_mod_cast (show ((b-1:ℕ):ℝ)≤M by linarith only[hl,hL,hbig,hc,hM])
 have hnuc:powN n (2+y-5/10000)≤ nu n c:=by
  apply le_of_mul_le_mul_left _ hp
  have hy:nu n (c+1)=powN n (1+y):=by
   rw[show c+1=b by unfold c; omega]
   exact h.2.1
  refine le_trans ?_ (L83_m79 n c)
  rw[hy]
  refine le_trans (le_of_eq ?_)
   (mul_le_mul_of_nonneg_left hpow (show 0≤ powN n (1+y) from rpow_nonneg hp.le _))
  unfold powN
  rw[←rpow_add hp,show (1+y)+(2-5/10000)=1+(2+y-5/10000) by ring,
   rpow_add hp,rpow_one]
 have hm':=L83_m66 hn h hm u
 refine le_trans ?_ (L83_m78 hp hcM)
 have hx:0≤ powN n (-lam y-1/10000):=L83_m72 _ _
 have hz:0≤ powN n (2+y-5/10000):=L83_m72 _ _
 refine le_trans (le_of_eq ?_) (mul_le_mul hm' hnuc hz (hx.trans hm'))
 unfold powN
 rw[←rpow_add hp]
 congr 1
 ring
include hn h hm u in
theorem L83_m81:powN n (182/100)≤ nu M (b-1):=
 (L83_m15 hn (show (182:ℝ)/100≤2+y-lam y-6/10000 by linarith only[hm.2.2.2.1])).trans
  (L83_m80 hn h hm u)
include hn h hm u in
theorem L83_m82 (R:Block n) {X:Fam n}
  (hx:X∈retained b k y H M K):
  let c:=b-1
  let l:=(R∩leftV X).card
  let D:=(edgesIn c r/d M)^2*d l +
   (if y≤46/100 then (r c:ℝ)/nu M c else 0)^2*nu l c
  exp (D-1/100000*powN n (23/100)+powN n (1/5))≤ powN n (-1/100):=by
 intro c l D
 have hM:(leftV X).card=M:=(mem_filter.mp hx).2.1
 have hl:l≤M:=(card_le_card inter_subset_right).trans hM.le
 have hv:=L83_m81 hn h hm u
 apply L83_m75 hn
 rw[two_mul]
 exact add_le_add (L83_m71 hn h u hl) (L83_m73 hn u hv hl)
include hn in
theorem L83_m83:
  32*log n≤ powN n (1/100):=by
 have h1:=(L83_m14 hn).2.trans (L83_m15 hn (by norm_num:(1:ℝ)/1000≤1/100))
 linarith only[h1,(L83_m16 hn).1.2]
include hn h in
theorem L83_m84:
  ((b-1:ℕ):ℝ)≤4*log n:=by
 linarith only[(L83_m64 hn h).2.1,(L83_m51 hn).2.1]
include hn h u in
theorem L83_m85:
  edgesIn (b-1) r/d M≤ powN n (-99/100) ∧
  edgesIn (b-1) r/d M*powN n (109/100)+powN n (7/100) ≤
   2*powN n (55/100):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 let c:=b-1
 let f:=edgesIn c r
 obtain ⟨hm,hd,hc⟩:=L83_m70 hn u
 have hM:=L83_m68 u
 have hm':0<(M:ℝ):=L83_m69 hn u
 have he:f≤ c*(M:ℝ):=(L83_m67 u.prof.1 hc).1
 have hh:(c:ℝ)≤4*log n:=L83_m84 hn h
 have hL:=L83_m83 hn
 have ha:(n:ℝ)*f≤ powN n (1/100)*d M:=by
  have h1:(n:ℝ)≤2*M:=by linarith
  have h2:=mul_le_mul_of_nonneg_right h1 (cast_nonneg (α:=ℝ) c)
  have h3:=mul_le_mul_of_nonneg_right hh hm'.le
  have h4:(n:ℝ)*c≤ powN n (1/100)*M/4:=by
   linarith only[h2,h3,mul_le_mul_of_nonneg_right hL hm'.le]
  have hw:=mul_le_mul_of_nonneg_left hm
   (L83_m72 n (1/100))
  linarith only[hw,mul_le_mul_of_nonneg_right h4 hm'.le,mul_le_mul_of_nonneg_left he hp.le]
 have hb:f/d M≤ powN n (-99/100):=by
  apply (div_le_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ hp
  rw[←mul_assoc]
  have hu:(n:ℝ)*powN n (-99/100)=powN n (1/100):=by
   have hh:=L83_m59 hn 1 (-99/100)
   rw[show (1:ℝ)+(-99/100)=1/100 by norm_num] at hh
   simpa only [powN,rpow_one] using hh
  rw[hu]
  exact ha
 refine ⟨hb,?_⟩
 have hw:=mul_le_mul_of_nonneg_right hb
  (L83_m72 n (109/100))
 rw[L83_m59 hn] at hw
 rw[two_mul]
 exact add_le_add (hw.trans (L83_m15 hn (by norm_num))) (L83_m15 hn (by norm_num))
include hn h in
theorem L83_m86:
  ((b-1:ℕ):ℝ)≤ powN n (1/100):=by
 linarith only[(L83_m84 hn h),L83_m83 hn,(L83_m16 hn).1.2]
include hn h hm u in
theorem L83_m87 (R:Block n) {X:Fam n}
  (hx:X∈retained b k y H M K):
  let c:=b-1
  let a:=edgesIn c r/d M
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  let l:=(R∩leftV X).card
  let D:=a^2*d l+q^2*nu l c
  let t:=log 2+powN n (-45/100)
  let C:=a*powN n (109/100)+powN n (7/100)
  (-powN n (56/100))+(powN n (55/100)+((c:ℝ)*powN n (23/100)*t+D)+C)
≤ log n*(-1/100):=by
 intro c a q l D t C
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:(leftV X).card=M:=(mem_filter.mp hx).2.1
 have hsub:l≤M:=(card_le_card inter_subset_right).trans hM.le
 have hv:=L83_m81 hn h hm u
 have hD:D≤2*powN n (55/100):=by
  rw[two_mul]
  exact add_le_add ((L83_m71 hn h u hsub).trans (L83_m15 hn (by norm_num)))
   ((L83_m73 hn u hv hsub).trans (L83_m15 hn (by norm_num)))
 have hC:C≤2*powN n (55/100):=(L83_m85 hn h u).2
 have h1:=L83_m83 hn
 have hc:(c:ℝ)≤ powN n (1/100):=L83_m86 hn h
 have ht:t≤2:=by
  have hh:=L83_m15 hn (show (-45:ℝ)/100≤0 by norm_num)
  rw[show powN n 0=1 from rpow_zero _] at hh
  unfold t
  linarith only[hh,log_two_lt_d9]
 have h2:(c:ℝ)*powN n (23/100)*t≤2*powN n (55/100):=by
  have hz:0≤ powN n (23/100):=L83_m72 _ _
  have hw:=mul_le_mul_of_nonneg_right hc hz
  rw[L83_m59 hn] at hw
  have hu:=hw.trans (L83_m15 hn (show (1:ℝ)/100+23/100≤55/100 by norm_num))
  linarith only[hu,mul_le_mul_of_nonneg_left ht (mul_nonneg (cast_nonneg c) hz)]
 have h3:8*powN n (55/100)≤ powN n (56/100):=
  L83_m74 hn (by norm_num) (by norm_num)
 linarith only[hl,hD,hC,h1,h2,h3,L83_m15 hn (show (1:ℝ)/100≤55/100 by norm_num)]
include hn h hm u in
theorem L83_m88 (R:Block n) {X:Fam n}
  (hx:X∈retained b k y H M K) (N Z:ℝ) (hz:0≤Z)
  (hcnt:N≤ exp (-powN n (56/100))*Z):
  let c:=b-1
  let a:=edgesIn c r/d M
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  let l:=(R∩leftV X).card
  let D:=a^2*d l+q^2*nu l c
  let t:=log 2+powN n (-45/100)
  let C:=a*powN n (109/100)+powN n (7/100)
  N*exp (powN n (55/100)+((c:ℝ)*powN n (23/100)*t+D)+C) ≤
   powN n (-1/100)*Z:=by
 intro c a q l D t C
 let E:=powN n (55/100)+((c:ℝ)*powN n (23/100)*t+D)+C
 refine (mul_le_mul_of_nonneg_right hcnt (exp_pos E).le).trans ?_
 rw[mul_right_comm,←exp_add]
 apply mul_le_mul_of_nonneg_right _ hz
 unfold powN
 rw[rpow_def_of_pos (L83_m16 hn).1.1 (-1/100),exp_le_exp]
 exact L83_m87 hn h hm u R hx
theorem L83_m89 (cat:Catalog n) (u:Batch n b k y H M K r)
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hv:V⊆P)
  (j:Block n→ℝ) (hj:∀ U∈V,3/2*L n≤ j U∧j U≤U.card):
  let m:=(M:ℝ)/K
  let w:=∑ U∈V,((U.card:ℝ)-j U)
  (∑ U∈V,j U*(j U-g M)) ≤
   (m-g M)*(∑ U∈V,j U)+m*(∑ U∈V,((U.card:ℝ)-m)) +
   4*(K*exp (3/4)+(L n)^4*exp (10*sqrt (L n))) +
   (10*sqrt (L n)-3/2*L n)*w:=by
 intro m w
 have hsq:=L83_m49 cat u hp hv
 refine le_trans ?_ (add_le_add (add_le_add le_rfl hsq) le_rfl)
 unfold w
 simp only[mul_sum,←sum_add_distrib]
 apply sum_le_sum
 intro U hU
 have hu:U∈P:=hv hU
 have hsize:U.card∈Icc 1 (b-1)∧0< r U.card:=by
  have hq:=L83_m24 hp
  have hc:=mem_Icc.mpr (hq.2.2.2.1 U hu).2
  exact ⟨hc,by
   rw[←hq.2.2.2.2 _ hc]
   exact card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩⟩
 have hx:-(10*sqrt (L n))≤(U.card:ℝ)-m:=
  (abs_le.mp (u.prof.1.2.2.1 _ hsize.1 hsize.2)).1
 obtain ⟨hl,hr⟩:=hj U hU
 have h0:0≤(U.card:ℝ)-m+10*sqrt (L n)+(j U-3/2*L n):=
  by linarith only[hx,hl]
 unfold m at h0 ⊢
 linarith only[mul_nonneg h0 (sub_nonneg.mpr hr)]
theorem L83_m90 (cat:Catalog n) (u:Batch n b k y H M K r)
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  (hr:R.card=M) (hv:V⊆P) (z:ℝ) (hl:1/50≤ z) (hu:z≤31/50)
  (hβ:M/(K:ℝ)-g M≤86/1000):
  let m:=(M:ℝ)/K
  K*(z*log z)+log 2/2 *
    (K*(m-g M)*(1-z)+∑ U∈V,((U.card:ℝ)-m)) ≤
   -(15/1000)*K+log 2/2 *
    ((L n)^4*exp (10*sqrt (L n))+4*|((P \ V).card:ℝ)-K*z|):=by
 intro m
 have h1:=mul_le_mul_of_nonneg_left (L83_m48 cat u hp hr hv z hl hu)
  (show 0≤ log 2/2 from (half_pos L83_m11).le)
 have h2:=mul_le_mul_of_nonneg_left (L83_m10 hl hu hβ)
  (cast_nonneg (α:=ℝ) K)
 unfold m
 linarith only[h1,h2]
theorem L83_m91 {α:Type} (U:Finset α) (hu:U.Nonempty) (g:α→ℝ)
  (δ:ℝ) (hd:δ≤1) (hg:∀ x∈U,∀ y∈U,g x≤ g y+δ):
  (∑ x∈U,exp (g x))≤U.card*exp (av U g+δ^2):=by
 have hp:(0:ℝ)<U.card:=by exact_mod_cast card_pos.mpr hu
 let m:=av U g
 have hm:(∑ x∈U,g x)=m*U.card:=(div_eq_iff hp.ne').mp rfl
 have hh (x) (hx:x∈U):|g x-m|≤δ:=by
  have h1:=sum_le_sum (s:=U) (fun y hy=> hg x hx y hy)
  have h2:=sum_le_sum (s:=U) (fun y hy=> hg y hy x hx)
  rw[sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,
   nsmul_eq_mul,hm] at h1
  rw[sum_const,nsmul_eq_mul,hm] at h2
  exact abs_le.mpr ⟨le_of_mul_le_mul_right (by linarith only[h2]) hp,
   le_of_mul_le_mul_right (by linarith only[h1]) hp⟩
 have hb:=sum_le_sum (s:=U) (fun x hx=>L83_m17 (hh x hx) hd)
 rw[sum_add_distrib,sum_add_distrib,sum_sub_distrib,
  sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
  nsmul_eq_mul,hm] at hb
 have hw:=mul_le_mul_of_nonneg_left (add_one_le_exp (δ^2))
  (cast_nonneg (α:=ℝ) U.card)
 calc
  _=exp m*∑ x∈U,exp (g x-m):=by
   rw[mul_sum]
   apply sum_congr rfl
   intro x _
   rw[←exp_add,add_comm m,sub_add_cancel]
  _≤ exp m*(U.card*exp (δ^2)):=
   mul_le_mul_of_nonneg_left (by linarith only[hw,hb]) (exp_pos _).le
  _=_:=by rw[exp_add]; exact mul_left_comm _ _ _
theorem L83_m92 {α:Type} [DecidableEq α] (U:Finset α)
  (x:α) (hx:x∈U) (k:ℕ) (f:Finset α→ℝ):
  (∑ S∈(U.erase x).powersetCard k,f (insert x S)) =
  ∑ S∈U.powersetCard (k+1) with x∈S,f S:=by
 refine sum_bij' (fun S _=> insert x S) (fun S _=>S.erase x)
  ?_ ?_ ?_ ?_ (fun _ _=> rfl)
 ·intro S hS
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp hS
  have h:x∉S:=fun hm=>(mem_erase.mp (hs hm)).1 rfl
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
   ⟨insert_subset_iff.mpr ⟨hx,hs.trans (erase_subset _ _)⟩,
    by rw[card_insert_of_notMem h,hc]⟩,mem_insert.mpr (Or.inl rfl)⟩
 ·intro S hS
  obtain ⟨hm,h⟩:=mem_filter.mp hS
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp hm
  refine mem_powersetCard.mpr ⟨?_,by rw[card_erase_of_mem h,hc]; omega⟩
  intro y hy
  obtain ⟨hne,hy'⟩:=mem_erase.mp hy
  exact mem_erase.mpr ⟨hne,hs hy'⟩
 ·intro S hS
  exact erase_insert (fun hm=>
   (mem_erase.mp ((mem_powersetCard.mp hS).1 hm)).1 rfl)
 ·intro S hS
  exact insert_erase (mem_filter.mp hS).2
theorem L83_m93 {α:Type} [DecidableEq α] (U:Finset α)
  (k:ℕ) (f:Finset α→ℝ):
  (∑ x∈U,∑ S∈(U.erase x).powersetCard k,f (insert x S)) =
   ((k+1:ℕ):ℝ)*(∑ S∈U.powersetCard (k+1),f S):=by
 calc
  _=∑ x∈U,∑ S∈U.powersetCard (k+1) with x∈S,f S:=
   sum_congr rfl (fun x hx=>L83_m92 U x hx k f)
  _=_:=by
   simp only[sum_filter]
   rw[sum_comm,mul_sum]
   apply sum_congr rfl
   intro S hS
   obtain ⟨hs,hc⟩:=mem_powersetCard.mp hS
   have he:(U.filter fun x=> x∈S)=S:=by
    ext x
    simp only[mem_filter]
    exact ⟨fun h=> h.2,fun h=>⟨hs h,h⟩⟩
   rw[←sum_filter,he,sum_const,nsmul_eq_mul,hc]
theorem L83_m94 {α:Type} [DecidableEq α] (U:Finset α)
  (k:ℕ) (f:Finset α→ℝ) (x y:α) (hx:x∈U) (hy:y∈U)
  (δ:ℝ) (hd:0≤δ) (hf:∀ S a b,f (insert a S)≤ f (insert b S)+δ):
  (∑ S∈(U.erase x).powersetCard k,f (insert x S)) ≤
  (∑ S∈(U.erase y).powersetCard k,f (insert y S)) +
   ((U.card-1).choose k:ℝ)*δ:=by
 by_cases he:x=y
 ·subst y
  exact le_add_of_nonneg_right (mul_nonneg (cast_nonneg _) hd)
 let T:=U.powersetCard (k+1)
 let Z:=((U.erase x).erase y).powersetCard k
 have hsplit (a b:α) (ha:a∈U) (hne:a≠b):
   (∑ S∈(U.erase a).powersetCard k,f (insert a S)) =
    (∑ S∈T with a∈S∧b∈S,f S) +
    (∑ S∈((U.erase a).erase b).powersetCard k,f (insert a S)):=by
  let V:=(U.erase a).powersetCard k
  have heq:(V.filter fun S=> b∉S)=((U.erase a).erase b).powersetCard k:=by
   ext S
   simp only[V,mem_filter,mem_powersetCard]
   constructor
   ·rintro ⟨⟨hs,hc⟩,hn⟩
    refine ⟨?_,hc⟩
    intro z hz
    exact mem_erase.mpr ⟨fun h=> hn (h ▸ hz),hs hz⟩
   ·rintro ⟨hs,hc⟩
    exact ⟨⟨hs.trans (erase_subset _ _),hc⟩,fun h=>
     (mem_erase.mp (hs h)).1 rfl⟩
  have hu:=L83_m92 U a ha k (fun S=> if b∈S then f S else 0)
  simp only[mem_insert,Ne.symm hne,false_or] at hu
  rw[←sum_filter,←sum_filter,filter_filter] at hu
  have hh:=sum_filter_add_sum_filter_not V (fun S=> b∈S)
   (fun S=> f (insert a S))
  rw[heq] at hh
  exact hh.symm.trans (congrArg (fun z=> z +
   (∑ S∈((U.erase a).erase b).powersetCard k,f (insert a S))) hu)
 have hz:((U.erase y).erase x).powersetCard k=Z:=by
  have h':(U.erase y).erase x=(U.erase x).erase y:=by
   ext z
   simp only[mem_erase]
   exact ⟨fun h=>⟨h.2.1,h.1,h.2.2⟩,fun h=>⟨h.2.1,h.1,h.2.2⟩⟩
  rw[h']
 have hc:(Z.card:ℝ)≤((U.card-1).choose k:ℝ):=by
  unfold Z
  rw[card_powersetCard]
  apply cast_le.mpr
  apply choose_le_choose
  rw[card_erase_of_mem (mem_erase.mpr ⟨Ne.symm he,hy⟩),
   card_erase_of_mem hx]
  omega
 have hu:=sum_le_sum (s:=Z) (fun S _=> hf S x y)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul] at hu
 have hv:(T.filter fun S=> y∈S∧x∈S)=T.filter fun S=> x∈S∧y∈S:=by
  ext S
  simp only[mem_filter,and_comm (a:=y∈S) (b:=x∈S)]
 rw[hsplit x y hx he,hsplit y x hy (Ne.symm he),hz,hv]
 change _+(∑ S∈Z,f (insert x S))≤_
 linarith only[hu,mul_le_mul_of_nonneg_right hc hd]
theorem L83_m95 {α:Type} [DecidableEq α] (U:Finset α)
  (k:ℕ) (hk:k≤U.card) (f:Finset α→ℝ)
  (δ:ℝ) (hd:0≤δ) (hu:δ≤1)
  (hf:∀ S a b,f (insert a S)≤ f (insert b S)+δ):
  (∑ S∈U.powersetCard k,exp (f S)) ≤
   (U.powersetCard k).card*exp (av (U.powersetCard k) f+k*δ^2):=by
 induction k generalizing U f with
 | zero=>
  have h:U.powersetCard 0={∅}:=by ext S; simp
  simp [h,av]
 | succ k ih=>
  let T:=U.powersetCard (k+1)
  let N:ℝ:=(U.card-1).choose k
  let m:ℝ:=(k+1:ℕ)
  let g:=fun x=> av ((U.erase x).powersetCard k) (fun S=> f (insert x S))
  have hU:U.Nonempty:=card_pos.mp (by omega)
  have hN:0<N:=cast_pos.mpr (choose_pos (by omega))
  have hm:0< m:=by unfold m; positivity
  have ht:(0:ℝ)<T.card:=by
   unfold T
   rw[card_powersetCard]
   exact cast_pos.mpr (choose_pos hk)
  have hc (x:α) (hx:x∈U):(((U.erase x).powersetCard k).card:ℝ)=N:=by
   rw[card_powersetCard,card_erase_of_mem hx]
  have hv (x:α) (hx:x∈U):
    N*g x=∑ S∈(U.erase x).powersetCard k,f (insert x S):=by
   unfold g av
   rw[hc x hx,mul_div_cancel₀ _ hN.ne']
  have hr:N*U.card=m*T.card:=by
   have h:=L83_m93 U k (fun _=>1)
   simp only[sum_const,nsmul_eq_mul,mul_one] at h
   have he:(∑ x∈U,(((U.erase x).powersetCard k).card:ℝ))=∑ _x∈U,N:=
    sum_congr rfl hc
   rw[he,sum_const,nsmul_eq_mul,mul_comm] at h
   exact h
  have hg:av U g=av T f:=by
   have he:N*(∑ x∈U,g x)=m*(∑ S∈T,f S):=by
    rw[mul_sum]
    exact (sum_congr rfl hv).trans (L83_m93 U k f)
   have hx:(0:ℝ)<U.card:=by exact_mod_cast card_pos.mpr hU
   unfold av
   apply (div_eq_iff hx.ne').mpr
   apply mul_left_cancel₀ hN.ne'
   rw[he]
   calc
    _=m*T.card*((∑ S∈T,f S)/T.card):=by field_simp
    _=_:=by rw[←hr]; ring
  have hdif (x) (hx:x∈U) (y) (hy:y∈U):g x≤ g y+δ:=by
   apply le_of_mul_le_mul_left _ hN
   rw[mul_add,hv x hx,hv y hy]
   exact L83_m94 U k f x y hx hy δ hd hf
  have hw:=L83_m91 U hU g δ hu hdif
  rw[hg] at hw
  have hstep (x) (hx:x∈U):
    (∑ S∈(U.erase x).powersetCard k,exp (f (insert x S))) ≤
     (N*exp (k*δ^2))*exp (g x):=by
   have hh:=ih (U.erase x) (by rw[card_erase_of_mem hx]; omega)
    (fun S=> f (insert x S)) (by
     intro S a b
     rw[insert_comm x a,insert_comm x b]
     exact hf _ _ _)
   rw[hc x hx,exp_add] at hh
   change _≤N*exp (k*δ^2)*exp (g x)
   unfold g
   rw[mul_right_comm,mul_assoc]
   simpa only [mul_comm,mul_left_comm,mul_assoc] using hh
  have hsum:=sum_le_sum hstep
  rw[L83_m93 U k (fun S=> exp (f S)),←mul_sum] at hsum
  apply le_of_mul_le_mul_left _ hm
  refine hsum.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg hN.le (exp_pos _).le)).trans
   (le_of_eq ?_))
  change N*exp (k*δ^2)*(U.card*exp (av T f+δ^2)) =
   m*(T.card*exp (av T f+((k.succ:ℕ):ℝ)*δ^2))
  rw[cast_succ,show av T f+((k:ℝ)+1)*δ^2 =
   k*δ^2+(av T f+δ^2) by ring,exp_add (k*δ^2),←mul_assoc m,
   ←hr]
  ring
theorem L83_m96 {α:Type} [DecidableEq α] (hn:cutoff≤ n) (U:Finset α)
  (k:ℕ) (hk:k≤U.card) (hu:U.card≤ n) (f:Finset α→ℝ) (D:ℝ)
  (hm:D≤ av (U.powersetCard k) f)
  (hf:∀ S a b,f (insert a S)≤ f (insert b S)+powN n (-81/100)):
  (((U.powersetCard k).filter fun S=> f S<D-powN n (-1/100)).card:ℝ) ≤
   exp (-powN n (56/100))*(U.powersetCard k).card:=by
 let T:=U.powersetCard k
 let t:=powN n (59/100)
 let δ:=powN n (-22/100)
 let F:=fun S:Finset α=> t*(D-f S)
 let A:=T.filter fun S=> f S<D-powN n (-1/100)
 have hp:=(L83_m16 hn).1.1
 have ht:0≤ t:=rpow_nonneg hp.le _
 have hd:0≤δ:=rpow_nonneg hp.le _
 have hd':δ≤1:=(L83_m15 hn (show (-22:ℝ)/100≤0 by norm_num)).trans
  (rpow_zero _).le
 have hT:(0:ℝ)<T.card:=by
  unfold T
  rw[card_powersetCard]
  exact cast_pos.mpr (choose_pos hk)
 have hstep (S) (a b:α):F (insert a S)≤F (insert b S)+δ:=by
  have he:t*powN n (-81/100)=δ:=by
   unfold t δ
   rw[L83_m59 hn,show (59:ℝ)/100+-81/100=-22/100 by norm_num]
  unfold F
  linarith only[he,mul_le_mul_of_nonneg_left (hf S b a) ht]
 have hE:av T F≤0:=by
  have h0:D*T.card≤∑ S∈T,f S:=(le_div_iff₀ hT).mp hm
  unfold av F
  rw[←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  apply (div_le_iff₀ hT).mpr
  rw[zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (by linarith only[h0])
 have hV:(k:ℝ)*δ^2≤ powN n (56/100):=by
  refine (mul_le_mul_of_nonneg_right (cast_le.mpr (hk.trans hu)) (sq_nonneg _)).trans
   (le_of_eq ?_)
  have he:=L83_m59 hn 1 ((-22/100)+(-22/100))
  rw[show (1:ℝ)+(-22/100+-22/100)=56/100 by norm_num,
   ←L83_m59 hn,show powN n 1=n from rpow_one _] at he
  rw[sq]
  exact he
 have hgap:2*powN n (56/100)≤ powN n (58/100):=
  L83_m74 hn (by norm_num) (by norm_num)
 have hpt (S) (h:S∈A):exp (powN n (58/100))≤ exp (F S):=by
  have hh:=(mem_filter.mp h).2
  have hmul:=mul_le_mul_of_nonneg_left (show powN n (-1/100)≤D-f S by linarith) ht
  unfold t at hmul
  rw[L83_m59 hn,show (59:ℝ)/100+-1/100=58/100 by norm_num] at hmul
  exact exp_le_exp.mpr hmul
 have hA:=sum_le_sum hpt
 rw[sum_const,nsmul_eq_mul] at hA
 apply le_of_mul_le_mul_right _ (exp_pos (powN n (58/100)))
 refine hA.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  (fun _ _ _=>(exp_pos _).le)).trans ?_)
 refine (L83_m95 U k hk F δ hd hd' hstep).trans ?_
 rw[mul_comm (exp (-powN n (56/100))),mul_assoc,←exp_add]
 exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
  change av T F+(k:ℝ)*δ^2≤_
  linarith only[hE,hV,hgap])) hT.le
theorem L83_m97 {α β:Type} [DecidableEq α] (hn:cutoff≤ n) (U:Finset α)
  (k:ℕ) (hk:k≤U.card) (hu:U.card≤ n) (Q:Finset β) (f:β→Finset α→ℝ)
  (D N:ℝ)
  (hm:∀ i∈Q,D≤ av (U.powersetCard k) (f i))
  (hf:∀ i∈Q,∀ S a b,f i (insert a S)≤ f i (insert b S)+powN n (-81/100))
  (hs:∀ S∈U.powersetCard k,
   N≤((Q.filter fun i=> f i S<D-powN n (-1/100)).card:ℝ)):
  N≤ exp (-powN n (56/100))*Q.card:=by
 let T:=U.powersetCard k
 have ht:(0:ℝ)<T.card:=by
  unfold T
  rw[card_powersetCard]
  exact cast_pos.mpr (choose_pos hk)
 have he:=sum_le_sum (s:=Q)
  (fun i hi=>L83_m96 hn U k hk hu (f i) D (hm i hi) (hf i hi))
 have ha:=sum_le_sum hs
 rw[sum_const,nsmul_eq_mul] at ha he
 simp only[card_filter,cast_sum] at ha he
 rw[sum_comm] at ha
 apply le_of_mul_le_mul_left _ ht
 refine ha.trans (he.trans (le_of_eq ?_))
 unfold T
 ring
theorem L83_m98 {U T:Block n} (hU:U⊆T) (l:ℕ):
  (∑ S∈T.powersetCard l,if U⊆S then (1:ℝ) else 0) =
   (T.powersetCard l).card*((l.choose U.card:ℝ)/T.card.choose U.card):=by
 let F:=(T.powersetCard l).filter (fun S=>U⊆S)
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 by_cases hk:U.card≤ l
 ·have hcard:F.card=((T \ U).powersetCard (l-U.card)).card:=by
   have hi (S:Block n) (hs:S∈F):(S \ U)∪U=S:=by
    have hu:=(mem_filter.mp hs).2
    ext z
    simp only[mem_union,Finset.mem_sdiff]
    constructor
    ·rintro (h|h)
     ·exact h.1
     ·exact hu h
    ·intro hz
     by_cases h:z∈U
     ·exact Or.inr h
     ·exact Or.inl ⟨hz,h⟩
   refine card_bij (fun S _=>S \ U) ?_ ?_ ?_
   ·intro S hs
    obtain ⟨hS,hu⟩:=mem_filter.mp hs
    obtain ⟨ht,hc⟩:=mem_powersetCard.mp hS
    refine mem_powersetCard.mpr ⟨?_,by rw[card_sdiff_of_subset hu,hc]⟩
    intro z hz
    obtain ⟨ha,hb⟩:=mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨ht ha,hb⟩
   ·intro S hs V hv he
    exact (hi S hs).symm.trans ((congrArg (fun Z=>Z∪U) he).trans (hi V hv))
   ·intro Y hY
    obtain ⟨hy,hc⟩:=mem_powersetCard.mp hY
    have hd:Disjoint Y U:=disjoint_left.mpr
     (fun _ hz=>(mem_sdiff.mp (hy hz)).2)
    have hm:Y∪U∈F:=by
     apply mem_filter.mpr
     refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,fun z hz=> mem_union.mpr (Or.inr hz)⟩
     ·intro z hz
      rcases mem_union.mp hz with h|h
      ·exact (mem_sdiff.mp (hy h)).1
      ·exact hU h
     ·rw[card_union_of_disjoint hd,hc,Nat.sub_add_cancel hk]
    refine ⟨Y∪U,hm,?_⟩
    ext z
    simp only[mem_union,Finset.mem_sdiff]
    exact ⟨fun h=> h.1.resolve_right h.2,fun h=>⟨Or.inl h,disjoint_left.mp hd h⟩⟩
  rw[card_powersetCard,card_sdiff_of_subset hU] at hcard
  change (F.card:ℝ)=_
  rw[hcard,card_powersetCard,←mul_div_assoc]
  apply (eq_div_iff (by exact_mod_cast (choose_pos (card_le_card hU)).ne':
   (T.card.choose U.card:ℝ)≠0)).mpr
  rw[mul_comm]
  exact_mod_cast (choose_mul (n:=T.card) hk).symm
 ·have he:F=∅:=by
   apply filter_eq_empty_iff.mpr
   intro S hS h
   exact hk ((card_le_card h).trans (mem_powersetCard.mp hS).2.le)
  change (F.card:ℝ)=_
  simp [he,choose_eq_zero_of_lt (lt_of_not_ge hk)]
theorem L83_m99 {T:Block n} {Z:Fam n} {i:ℕ}
  (hz:∀ U∈Z,U⊆T∧U.card=i) (l:ℕ):
  (∑ S∈T.powersetCard l,((Z.filter fun U=>U⊆S).card:ℝ)) =
   (T.powersetCard l).card*(Z.card*((l.choose i:ℝ)/T.card.choose i)):=by
 have he (S:Block n):((Z.filter fun U=>U⊆S).card:ℝ) =
   ∑ U∈Z,if U⊆S then (1:ℝ) else 0:=by
  rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 simp only[he]
 rw[sum_comm]
 calc
  _=∑ _U∈Z,(T.powersetCard l).card*((l.choose i:ℝ)/T.card.choose i):=by
   apply sum_congr rfl
   intro U hU
   rw[L83_m98 (hz _ hU).1,(hz _ hU).2]
  _=_:=by rw[sum_const,nsmul_eq_mul,mul_left_comm]
theorem L83_m100 {T:Block n} {Q:Fam n} {c:ℕ} (hq:Q∈shapes T K c r)
  (hc:1≤ c) (l:ℕ):
  (∑ S∈T.powersetCard l,((inside Q∩pairs S).card:ℝ)) =
   (T.powersetCard l).card*(edgesIn c r*(d l/d T.card)) ∧
  (∑ S∈T.powersetCard l,countIn c Q S) =
   (T.powersetCard l).card*(r c*((l.choose c:ℝ)/T.card.choose c)):=by
 obtain ⟨hd,_,_,hsize,hcount⟩:=L83_m24 hq
 have hu (U) (h:U∈Q):U⊆T:=(hsize U h).1
 constructor
 ·have he (e) (h:e∈inside Q):e⊆T∧e.card=2:=by
   obtain ⟨U,hU,hp⟩:=mem_biUnion.mp h
   obtain ⟨hs,hc'⟩:=mem_powersetCard.mp hp
   exact ⟨hs.trans (hu U hU),hc'⟩
  have hi:((inside Q).card:ℝ)=edgesIn c r:=by
   have hx:=L83_m30 hd univ
   simp only[inter_univ,pairs,card_powersetCard] at hx
   exact hx.trans (L83_m26 hq d)
  have hw (S:Block n):inside Q∩pairs S=(inside Q).filter fun e=> e⊆S:=by
   ext e
   simp only[mem_filter,mem_inter,pairs,mem_powersetCard]
   exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,(he _ h.1).2⟩⟩
  simp only[hw]
  rw[L83_m99 he,hi]
  rfl
 ·let Z:=Q.filter fun U=>U.card=c
  have hx (U) (h:U∈Z):U⊆T∧U.card=c:=
   ⟨hu U (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hcard:Z.card=r c:=hcount c (mem_Icc.mpr ⟨hc,le_rfl⟩)
  have he (S:Block n):countIn c Q S=((Z.filter fun U=>U⊆S).card:ℝ):=by
   unfold countIn num Z
   apply congrArg (fun Z:Fam n=>(Z.card:ℝ))
   ext U
   simp only[mem_filter,and_assoc]
  simp only[he]
  rw[L83_m99 hx,hcard]
theorem L83_m101 {T:Block n} {Q:Fam n} {c:ℕ} (hq:Q∈shapes T K c r)
  (hc:1≤ c) (hl:j≤T.card) (y:ℝ):
  let a:=edgesIn c r/d T.card
  let q:=if y≤46/100 then (r c:ℝ)/nu T.card c else 0
  av (T.powersetCard j) (fun S=>
   a*((inside Q∩pairs S).card:ℝ)+q*countIn c Q S) =
   a^2*d j+q^2*nu j c:=by
 intro a q
 obtain ⟨he,hb⟩:=L83_m100 hq hc j
 have hm:((T.powersetCard j).card:ℝ)≠0:=by
  rw[card_powersetCard]
  exact (cast_pos.mpr (choose_pos hl)).ne'
 have hq':q*(r c*((j.choose c:ℝ)/T.card.choose c))=q^2*nu j c:=by
  have hr:(j.choose c:ℝ)/T.card.choose c=nu j c/nu T.card c:=by
   unfold nu
   rw[mul_div_mul_right _ _ (by positivity:(2:ℝ)^(-d c)≠0)]
  rw[hr]
  unfold q
  split <;> ring
 unfold av
 rw[sum_add_distrib,←mul_sum,←mul_sum,he,hb]
 apply (div_eq_iff hm).mpr
 rw[add_mul]
 congr 1
 ·unfold a
  ring
 ·rw[←hq']
  ring
theorem L83_m102 {Q:Fam n} {c:ℕ} (hd:disj Q) (hs:∀ U∈Q,U.card≤ c)
  (a q:ℝ) (ha:0≤ a) (hq:0≤ q) (S:Block n) (x z:Fin n):
  let F:=fun T:Block n=>
   a*((inside Q∩pairs T).card:ℝ)+q*countIn c Q T
  F (insert x S)≤F (insert z S)+(a*c+q):=by
 intro F
 let G:=fun (T U:Block n)=> a*d (U∩T).card +
  q*(if U.card=c∧U⊆T then (1:ℝ) else 0)
 have he (T:Block n):F T=∑ U∈Q,G T U:=by
  unfold F G countIn
  rw[L83_m30 hd,L7,sum_add_distrib,←mul_sum,←mul_sum]
  congr 2
  ·apply sum_congr rfl
   intro U _
   exact L83_m31 U T
  ·apply sum_congr rfl
   intro U _
   by_cases h:U.card=c∧U⊆T
   ·simp only[if_pos h]
   ·simp only[if_neg h]
 have hstep (U) (hU:U∈Q):
   G (insert x S) U≤G (insert z S) U+(if x∈U then a*c+q else 0):=by
  have h1:(U∩insert x S)⊆insert x (U∩insert z S):=by
   intro v hv
   obtain ⟨hu,ht⟩:=mem_inter.mp hv
   rcases mem_insert.mp ht with h|h
   ·exact mem_insert.mpr (Or.inl h)
   ·exact mem_insert.mpr (Or.inr
     (mem_inter.mpr ⟨hu,mem_insert.mpr (Or.inr h)⟩))
  unfold G
  by_cases hx:x∈U
  ·rw[if_pos hx]
   let i:=(U∩insert z S).card
   have hi:i≤ c:=(card_le_card inter_subset_left).trans (hs U hU)
   have hv:d (U∩insert x S).card≤ d i+c:=by
    have hw:(U∩insert x S).card≤ i+1:=
     (card_le_card h1).trans (card_insert_le _ _)
    have hh:(i+1).choose 2=i.choose 2+i:=by
     simpa only [choose_one_right,add_comm] using choose_succ_succ i 1
    have ht:=choose_le_choose 2 hw
    rw[hh] at ht
    unfold d
    exact_mod_cast (show (U∩insert x S).card.choose 2≤ i.choose 2+c by omega)
   have hk:=mul_le_mul_of_nonneg_left hv ha
   unfold i at hk
   split_ifs <;> linarith only[hk,hq]
  ·rw[if_neg hx]
   have hu:∀ v∈U,v∈insert x S→ v∈insert z S:=by
    intro v hv hv'
    rcases mem_insert.mp hv' with h|h
    ·exact (hx (h ▸ hv)).elim
    ·exact mem_insert.mpr (Or.inr h)
   have hb:U∩insert x S⊆U∩insert z S:=by
    intro v hv
    obtain ⟨ha,hb⟩:=mem_inter.mp hv
    exact mem_inter.mpr ⟨ha,hu v ha hb⟩
   have hh:d (U∩insert x S).card≤ d (U∩insert z S).card:=
    cast_le.mpr (choose_le_choose 2 (card_le_card hb))
   rw[add_zero]
   apply add_le_add (mul_le_mul_of_nonneg_left hh ha)
   apply mul_le_mul_of_nonneg_left _ hq
   split
   next h=>
    rw[if_pos (show U.card=c∧U⊆insert z S from
     ⟨h.1,fun v hv=> hu v hv (h.2 hv)⟩)]
   next=> split <;> norm_num
 have hc:(Q.filter fun U=> x∈U).card≤1:=by
  apply card_le_one.mpr
  intro V hV W hW
  obtain ⟨hv,hv'⟩:=mem_filter.mp hV
  obtain ⟨hw,hw'⟩:=mem_filter.mp hW
  exact L83_m39 hd hv hw hv' hw'
 have hsum:=sum_le_sum hstep
 rw[sum_add_distrib (f:=G (insert z S)) (g:=fun U=> if x∈U then a*c+q else 0),
  ←sum_filter (fun U=> x∈U) (fun _=> a*c+q),sum_const,nsmul_eq_mul] at hsum
 rw[he,he]
 have hh:=mul_le_mul_of_nonneg_right (show ((Q.filter fun U=> x∈U).card:ℝ)≤1 by
  exact_mod_cast hc) (show 0≤ a*c+q by positivity)
 linarith only[hsum,hh]
include hn h hm u in
theorem L83_m103:
  let c:=b-1
  let a:=edgesIn c r/d M
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  a*c+q≤ powN n (-81/100):=by
 intro c a q
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hc:(c:ℝ)≤ powN n (1/100):=L83_m86 hn h
 have ha:a≤ powN n (-99/100):=(L83_m85 hn h u).1
 have he:a*c≤ powN n (-82/100):=by
  refine (mul_le_mul ha hc (cast_nonneg _) (rpow_nonneg hp.le _)).trans ?_
  rw[L83_m59 hn]
  exact L83_m15 hn (by norm_num)
 have hv:=L83_m81 hn h hm u
 have hq:q≤ powN n (-82/100):=by
  have hz:0≤ powN n (-82/100):=L83_m72 _ _
  unfold q
  split
  ·apply (div_le_iff₀ ((rpow_pos_of_pos hp _).trans_le hv)).mpr
   refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hz)
   rw[L83_m59 hn,show (-82:ℝ)/100+182/100=1 by norm_num]
   have hb:(r c:ℝ)≤ n:=(L83_m67 u.prof.1 (L83_m70 hn u).2.2).2.trans
    (cast_le.mpr u.params.2.1)
   simpa only [powN,rpow_one] using hb
  ·exact hz
 have hw:2*powN n (-82/100)≤ powN n (-81/100):=
  L83_m74 hn (by norm_num) (by norm_num)
 linarith only[he,hq,hw]
theorem L83_m104 {A B T:Block n} (ha:A⊆T) (hb:B⊆T)
  (hc:A.card=B.card) (g:Block n→ℕ)
  (hs:∀ (e:Equiv.Perm (Fin n)),T.map e.toEmbedding=T →
    ∀ V:Block n,g V≤ g (V.map e.toEmbedding)):g A≤ g B:=by
 suffices h:∀ m:ℕ,∀ V:Block n,V⊆T→V.card=B.card →
   (V \ B).card≤ m→ g V≤ g B from h _ A ha hc le_rfl
 intro m
 induction m with
 | zero=>
  intro V _ he hv
  have hsub:V⊆B:=sdiff_eq_empty_iff_subset.mp
   (card_eq_zero.mp (by omega))
  rw[eq_of_subset_of_card_le hsub he.ge]
 | succ m ih=>
  intro V hV he hv
  by_cases hsub:V⊆B
  ·rw[eq_of_subset_of_card_le hsub he.ge]
  obtain ⟨x,hx⟩:=sdiff_nonempty.mpr hsub
  obtain ⟨y,hy⟩:=card_pos.mp (show 0<(B \ V).card by
   rw[←card_sdiff_comm he]
   exact card_pos.mpr ⟨x,hx⟩)
  obtain ⟨hxV,hxB⟩:=mem_sdiff.mp hx
  obtain ⟨hyB,hyV⟩:=mem_sdiff.mp hy
  let e:=Equiv.swap x y
  have hm (S:Block n) (z:Fin n):z∈S.map e.toEmbedding↔e z∈S:=
   mem_map_equiv
  have hT:T.map e.toEmbedding=T:=by
   ext z
   rw[hm]
   by_cases h1:z=x
   ·subst z
    rw[show e x=y from Equiv.swap_apply_left x y]
    exact iff_of_true (hb hyB) (hV hxV)
   by_cases h2:z=y
   ·subst z
    rw[show e y=x from Equiv.swap_apply_right x y]
    exact iff_of_true (hV hxV) (hb hyB)
   rw[show e z=z from Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hd:V.map e.toEmbedding \ B⊆(V \ B).erase x:=by
   intro z hz
   obtain ⟨hz,hzB⟩:=mem_sdiff.mp hz
   rw[hm] at hz
   have h1:z≠x:=by
    intro h
    subst z
    rw[show e x=y from Equiv.swap_apply_left x y] at hz
    exact hyV hz
   have h2:z≠y:=fun h=> hzB (h.symm ▸ hyB)
   rw[show e z=z from Equiv.swap_apply_of_ne_of_ne h1 h2] at hz
   exact mem_erase.mpr ⟨h1,mem_sdiff.mpr ⟨hz,hzB⟩⟩
  have hu:V.map e.toEmbedding⊆T.map e.toEmbedding:=map_subset_map.mpr hV
  rw[hT] at hu
  refine (hs e hT V).trans (ih _ hu (by rw[card_map,he]) ?_)
  refine (card_le_card hd).trans ?_
  rw[card_erase_of_mem hx]
  omega
theorem L83_m105 {Q:Fam n} {T:Block n} {c:ℕ} (hq:Q∈shapes T K c r)
  (e:Equiv.Perm (Fin n)) (he:T.map e.toEmbedding=T):
  Q.map e.finsetCongr.toEmbedding∈shapes T K c r:=by
 let φ:=e.finsetCongr.toEmbedding
 have hφ (W:Block n):φ W=W.map e.toEmbedding:=rfl
 simp only[shapes,bins,mem_filter,mem_univ,true_and] at hq ⊢
 obtain ⟨⟨hd,hu,hk,hs⟩,hr⟩:=hq
 refine ⟨⟨?_,?_,by rw[card_map,hk],?_⟩,?_⟩
 ·intro U hU V hV hne
  obtain ⟨U',hu',rfl⟩:=mem_map.mp hU
  obtain ⟨V',hv',rfl⟩:=mem_map.mp hV
  exact (disjoint_map e.toEmbedding).mpr
   (hd hu' hv' (fun h=> hne (congrArg φ h)))
 ·change unionV (Q.map φ)=T
  have hh:unionV (Q.map φ)=(unionV Q).map e.toEmbedding:=by
   ext v
   rw[mem_map_equiv]
   simp only[unionV,mem_biUnion,id]
   constructor
   ·rintro ⟨W,hw,hv⟩
    obtain ⟨W',hw',rfl⟩:=mem_map.mp hw
    rw[hφ] at hv
    exact ⟨W',hw',mem_map_equiv.mp hv⟩
   ·rintro ⟨W,hw,hv⟩
    refine ⟨φ W,(mem_map' φ).mpr hw,?_⟩
    rw[hφ,mem_map_equiv]
    exact hv
  rw[hh,hu,he]
 ·intro U hU
  obtain ⟨V,hv,rfl⟩:=mem_map.mp hU
  simpa only [Equiv.toEmbedding_apply,Equiv.finsetCongr_apply,card_map] using hs V hv
 ·intro j hj
  rw[filter_map,card_map,←hr j hj]
  apply congrArg card
  apply filter_congr
  intro U _
  change (φ U).card=j↔U.card=j
  rw[hφ,card_map]
theorem L83_m106 (Q:Fam n) (R:Block n) (c:ℕ) (e:Equiv.Perm (Fin n))
  (hd:disj Q) (hd':disj (Q.map e.finsetCongr.toEmbedding)):
  let Q':=Q.map e.finsetCongr.toEmbedding
  let R':=R.map e.toEmbedding
  ((inside Q'∩pairs R').card:ℝ)=((inside Q∩pairs R).card:ℝ) ∧
   countIn c Q' R'=countIn c Q R:=by
 intro Q' R'
 constructor
 ·rw[L83_m30 hd',L83_m30 hd,sum_map]
  apply sum_congr rfl
  intro U _
  rw[L83_m31,L83_m31]
  change d (U.map e.toEmbedding∩R.map e.toEmbedding).card=_
  rw[←map_inter,card_map]
 ·unfold Q' R' countIn
  rw[L7,L7,sum_map]
  apply sum_congr rfl
  intro U _
  simp only[Equiv.toEmbedding_apply,Equiv.finsetCongr_apply,card_map,
   map_subset_map]
  by_cases h:U.card=c∧U⊆R
  ·simp only[if_pos h]
  ·simp only[if_neg h]
theorem L83_m107 (T:Block n) (c K:ℕ) (r:Profile) (a q t:ℝ)
  (R:Block n) (S:Block n) (hs:S∈T.powersetCard (R∩T).card):
  let A:=shapes T K c r
  let F:=fun Q:Fam n=> fun V:Block n=>
   a*((inside Q∩pairs V).card:ℝ)+q*countIn c Q V
  (A.filter fun Q=>F Q R< t).card≤(A.filter fun Q=>F Q S< t).card:=by
 intro A F
 let g:=fun V=>(A.filter fun Q=>F Q V< t).card
 have he:g R=g (R∩T):=by
  unfold g
  apply congrArg card
  apply filter_congr
  intro Q hQ
  have hh:=L83_m24 hQ
  have hsub (U) (hU:U∈Q):U⊆T:=(hh.2.2.2.1 U hU).1
  have heq (U) (hU:U∈Q):U∩R=U∩(R∩T):=by
   ext x
   simp only[mem_inter]
   exact ⟨fun h=>⟨h.1,h.2,hsub U hU h.1⟩,fun h=>⟨h.1,h.2.1⟩⟩
  have h₁:((inside Q∩pairs R).card:ℝ)=((inside Q∩pairs (R∩T)).card:ℝ):=by
   rw[L83_m30 hh.1,L83_m30 hh.1]
   apply sum_congr rfl
   intro U hU
   rw[L83_m31,L83_m31,heq U hU]
  have h₂:countIn c Q R=countIn c Q (R∩T):=by
   unfold countIn
   rw[L7,L7]
   apply sum_congr rfl
   intro U hU
   have he':U⊆R↔U⊆R∩T:=
    ⟨fun h x hx=> mem_inter.mpr ⟨h hx,hsub U hU hx⟩,fun h=>
     h.trans inter_subset_left⟩
   simp only[he']
   by_cases h:U.card=c∧U⊆R∩T
   ·simp only[if_pos h]
   ·simp only[if_neg h]
  unfold F
  rw[h₁,h₂]
 refine he.le.trans (L83_m104 inter_subset_right (mem_powersetCard.mp hs).1
  (mem_powersetCard.mp hs).2.symm g ?_)
 intro e he' V
 let φ:=e.finsetCongr.toEmbedding
 have hsub:(A.filter fun Q=>F Q V< t).map e.finsetCongr.finsetCongr.toEmbedding ⊆
   (A.filter fun Q=>F Q (V.map e.toEmbedding)< t):=by
  intro Q' hQ'
  obtain ⟨Q,hQ,rfl⟩:=mem_map.mp hQ'
  obtain ⟨hq,hf⟩:=mem_filter.mp hQ
  have hx:=L83_m105 hq e he'
  refine mem_filter.mpr ⟨hx,?_⟩
  obtain ⟨h1,h2⟩:=L83_m106 Q V c e (L83_m24 hq).1 (L83_m24 hx).1
  change F (Q.map φ) (V.map e.toEmbedding)< t
  unfold F φ
  rw[h1,h2]
  exact hf
 have hh:=card_le_card hsub
 rw[card_map] at hh
 exact hh
include hn h hm u in
theorem L83_m108 (R T:Block n) (hT:T.card=M):
  let c:=b-1
  let a:=edgesIn c r/d M
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  let l:=(R∩T).card
  let D:=a^2*d l+q^2*nu l c
  let B:=fun Q:Fam n=> a*((inside Q∩pairs R).card:ℝ)+q*countIn c Q R
  let all:=shapes T K c r
  ((all.filter fun Q=>B Q<D-powN n (-1/100)).card:ℝ) ≤
   exp (-powN n (56/100))*all.card:=by
 intro c a q l D B all
 let F:=fun Q:Fam n=> fun S:Block n=>
  a*((inside Q∩pairs S).card:ℝ)+q*countIn c Q S
 have hl:l≤T.card:=card_le_card inter_subset_right
 have hu:T.card≤ n:=hT.le.trans u.params.2.1
 have hc:1≤ c:=(L83_m70 hn u).2.2
 have ha:0≤ a:=div_nonneg
  (sum_nonneg fun j _=> mul_nonneg (cast_nonneg _) (cast_nonneg _))
  (cast_nonneg _)
 have hq:0≤ q:=by
  unfold q
  split
  ·unfold nu
   positivity
  ·exact le_rfl
 apply L83_m97 hn T l hl hu all F D
 ·intro Q hQ
  have he:=L83_m101 hQ hc hl y
  rw[hT] at he
  exact he.ge
 ·intro Q hQ S x z
  have hh:=L83_m24 hQ
  exact (L83_m102 (c:=c) hh.1 (fun U hU=>(hh.2.2.2.1 U hU).2.2) a q ha hq S x z).trans
   (add_le_add le_rfl (L83_m103 hn h hm u))
 ·intro S hS
  exact cast_le.mpr (L83_m107 T c K r a q (D-powN n (-1/100)) R S hS)
theorem L83_m109 {m x y:ℝ} (hm:0< m) (hx:x< m) (hy:y≤ m):
  x+(m-x)*log ((m-x)/m)-(y-x)*log ((m-x)/m) ≤
  y+(m-y)*log ((m-y)/m):=by
 rcases hy.eq_or_lt with h|h
 ·subst y
  linarith only[hx]
 have ha:=sub_pos.mpr hx
 have hb:=sub_pos.mpr h
 have ht:=mul_le_mul_of_nonneg_right
  (log_le_sub_one_of_pos (div_pos ha hb)) hb.le
 rw[log_div ha.ne' hb.ne',sub_mul ((m-x)/(m-y)) 1,div_mul_cancel₀ _ hb.ne'] at ht
 rw[log_div ha.ne' hm.ne',log_div hb.ne' hm.ne']
 linarith only[ht]
theorem L83_m110 {m j:ℕ} (hm:(0:ℝ)< m) (hj:j≤ m):
  (m:ℝ)^j≤ exp (j+((m:ℝ)-j)*log (((m:ℝ)-j)/m))*m.descFactorial j:=by
 induction j with
 | zero=>
  simp [div_self hm.ne']
 | succ j ih=>
  have hj':j≤ m:=by omega
  have hx:(j:ℝ)< m:=by exact_mod_cast (show j< m by omega)
  have hs:((j.succ:ℕ):ℝ)≤ m:=by exact_mod_cast hj
  have hv:0<(m:ℝ)-j:=by linarith
  have hh:=L83_m109 hm hx hs
  rw[cast_succ] at hh
  let t:=(j:ℝ)+((m:ℝ)-j)*log (((m:ℝ)-j)/m)
  let r:=((m:ℝ)-j)/m
  have hr:0< r:=div_pos hv hm
  have he:t-log r≤((j.succ:ℕ):ℝ) +
    ((m:ℝ)-j.succ)*log (((m:ℝ)-j.succ)/m):=by
   rw[cast_succ]
   unfold t r
   linarith only[hh]
  calc
   _=(m:ℝ)^j*m:=pow_succ _ _
   _≤(exp t*m.descFactorial j)*m:=
    mul_le_mul_of_nonneg_right (ih hj') hm.le
   _=exp (t-log r)*m.descFactorial (j+1):=by
    rw[descFactorial_succ,cast_mul,cast_sub hj',exp_sub,exp_log hr]
    unfold r
    field_simp
   _≤_:=mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (cast_nonneg _)
theorem L83_m111 {m j:ℕ} (hm:(0:ℝ)< m) (hj:2*(j:ℝ)≤ m):
  (m:ℝ)^j≤ exp (2*(j:ℝ)^2/m)*m.descFactorial j:=by
 have hx:(j:ℝ)< m:=by linarith
 have ha:=sub_pos.mpr hx
 have ht:=L83_m109 hm hx hm.le
 rw[sub_zero,div_self hm.ne',log_one] at ht
 have h1:=log_le_sub_one_of_pos (div_pos hm ha)
 rw[log_div hm.ne' ha.ne'] at h1
 have h2:(m:ℝ)/((m:ℝ)-j)-1≤2*(j:ℝ)/m:=by
  have h3:(m:ℝ)/((m:ℝ)-j)-1=(j:ℝ)/((m:ℝ)-j):=by field_simp; ring
  rw[h3]
  apply (div_le_div_iff₀ ha hm).mpr
  linarith only[mul_le_mul_of_nonneg_right hj (cast_nonneg (α:=ℝ) j)]
 refine (L83_m110 hm (by exact_mod_cast hx.le:j≤ m)).trans ?_
 apply mul_le_mul_of_nonneg_right _ (cast_nonneg _)
 apply exp_le_exp.mpr
 rw[log_div ha.ne' hm.ne'] at ht ⊢
 have h3:=mul_le_mul_of_nonneg_left (h1.trans h2) (cast_nonneg (α:=ℝ) j)
 rw[←mul_div_assoc] at h3
 rw[show 2*(j:ℝ)^2=(j:ℝ)*(2*j) by ring]
 linarith only[ht,h3]
include hn u in
theorem L83_m112
  {j:ℕ} (hj:(j:ℝ)≤ powN n (23/100)):
  (M:ℝ)^j≤ exp (powN n (-1/100)/2)*M.descFactorial j:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:=L83_m68 u
 have hm:(0:ℝ)<M:=L83_m69 hn u
 have hs:powN n (-1/100)≤1:=
  (L83_m15 hn (by norm_num:(-1:ℝ)/100≤0)).trans (rpow_zero _).le
 have h1:8*powN n (46/100)≤ powN n (-1/100+1):=
  L83_m74 hn (by norm_num) (by norm_num)
 rw[←L83_m59 hn,show powN n 1=n from rpow_one _] at h1
 have h2:=pow_le_pow_left₀ (cast_nonneg _) hj 2
 rw[sq (powN _ _),L83_m59 hn,show (23:ℝ)/100+23/100=46/100 by norm_num] at h2
 have h3:=hj.trans (L83_m15 hn (show (23:ℝ)/100≤46/100 by norm_num))
 have hj':2*(j:ℝ)≤M:=by
  linarith only[h1,h3,hM,mul_le_mul_of_nonneg_right hs hp.le,hp]
 refine (L83_m111 hm hj').trans ?_
 apply mul_le_mul_of_nonneg_right _ (cast_nonneg _)
 apply exp_le_exp.mpr
 apply (div_le_iff₀ hm).mpr
 have h4:=mul_le_mul_of_nonneg_left (show (n:ℝ)≤2*M by linarith)
  (L83_m72 n (-1/100))
 linarith only[h1,h2,h4]
theorem L83_m113 {m j:ℕ} (hm:(0:ℝ)< m) (hj:(j:ℝ)≤ m/100000):
  (m:ℝ)^j≤ exp (2/100000*(j:ℝ))*m.descFactorial j:=by
 refine (L83_m111 hm (by linarith:2*(j:ℝ)≤ m)).trans ?_
 apply mul_le_mul_of_nonneg_right _ (cast_nonneg _)
 apply exp_le_exp.mpr
 apply (div_le_iff₀ hm).mpr
 linarith only[mul_le_mul_of_nonneg_right hj (cast_nonneg (α:=ℝ) j)]
theorem L83_m114 {m j:ℕ} {v:ℝ} (hm:(0:ℝ)< m)
  (hj:(j:ℝ)≤99/100*m) (hv:v*m≤ j):
  (m:ℝ)^j≤ exp (m*(v+(1-v)*log (1-v))+5*(j-v*m))*m.descFactorial j:=by
 have hx:(j:ℝ)< m:=by linarith
 have hu:(1:ℝ)/100≤((m:ℝ)-j)/m:=(le_div_iff₀ hm).mpr (by linarith)
 have h1:(-5:ℝ)≤ log (((m:ℝ)-j)/m):=by
  refine le_trans ?_ (log_le_log (by positivity) hu)
  rw[show (1:ℝ)/100=1/50/2 by norm_num,log_div (by norm_num) (by norm_num)]
  linarith only[log_two_lt_d9,L83_m6.2.2]
 have h2:=L83_m109 hm hx (hv.trans hx.le)
 rw[show ((m:ℝ)-v*m)/m=1-v by field_simp] at h2
 refine (L83_m110 hm (by exact_mod_cast hx.le:j≤ m)).trans ?_
 apply mul_le_mul_of_nonneg_right _ (cast_nonneg _)
 apply exp_le_exp.mpr
 linarith only[h2,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hv)]
include hn in
theorem L83_m115 {x y L₀ η p:ℝ} (i:ℕ)
  (hx:0≤ x) (hy:0≤ y) (hL:0≤L₀)
  (hη:0≤η) (hη':η≤ powN n (-478/1000))
  (hp:p≤ powN n (-478/1000))
  (h:(1-η)*L₀*x≤(2:ℝ)^i*exp p*y):
  L₀*x≤(2:ℝ)^i*exp (powN n (-47/100))*y:=by
 have hz:3*powN n (-478/1000)≤ powN n (-47/100):=
  L83_m74 hn (by norm_num) (by norm_num)
 have he':powN n (-47/100)≤1:=
  (L83_m15 hn (show (-47:ℝ)/100≤0 by norm_num)).trans (rpow_zero _).le
 have h1:1≤ exp (2*η)*(1-η):=by
  have hpos:0≤1-2*η:=by linarith only[hη',hz,he',hη]
  have hh:=mul_le_mul_of_nonneg_right (add_one_le_exp (2*η))
   (show 0≤1-η by linarith)
  linarith only[hh,mul_nonneg hη hpos]
 have h2:2*η+p≤ powN n (-47/100):=by linarith only[hη',hp,hz]
 calc
  _≤ exp (2*η)*((1-η)*L₀*x):=by
   have hh:=mul_le_mul_of_nonneg_right h1 (mul_nonneg hL hx)
   linarith only[hh]
  _≤ exp (2*η)*((2:ℝ)^i*exp p*y):=
   mul_le_mul_of_nonneg_left h (exp_pos _).le
  _=(2:ℝ)^i*exp (2*η+p)*y:=by rw[exp_add]; ac_rfl
  _≤_:=mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h2) (by positivity)) hy
include hn h u in
theorem L83_m116
  (Δ:ℝ) (hΔ:Δ≤ powN n (5101/10000)):
  100000*((b-1:ℕ):ℝ)*(1+Δ)/M≤ powN n (-478/1000) ∧
  2*((b-1:ℕ):ℝ)*powN n (-489/1000)≤ powN n (-478/1000):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:=L83_m68 u
 have hm:(0:ℝ)<M:=L83_m69 hn u
 have hc:=L83_m86 hn h
 have h0:400000≤ powN n (1/1000):=by
  linarith only[(L83_m14 hn).2,hl]
 have hz (x:ℝ):0≤ powN n x:=L83_m72 _ _
 constructor
 ·have h1:1+Δ≤2*powN n (5101/10000):=by
   have hh:=L83_m15 hn (show (1:ℝ)/1000≤5101/10000 by norm_num)
   linarith only[hh,h0,hΔ]
  have h2:=mul_le_mul_of_nonneg_left h1
   (cast_nonneg (α:=ℝ) (b-1))
  have h3:=mul_le_mul_of_nonneg_right hc (hz (5101/10000))
  rw[L83_m59 hn] at h3
  have h4:=mul_le_mul_of_nonneg_left hM (hz (-478/1000))
  have h6:400000*powN n (1/100+5101/10000)≤ powN n (-478/1000+1):=
   L83_m74 hn (by norm_num) (by norm_num)
  rw[←L83_m59 hn (-478/1000) 1,show powN n 1=n from rpow_one _] at h6
  apply (div_le_iff₀ hm).mpr
  linarith only[h2,h3,h4,h6,mul_nonneg (hz (-478/1000)) hp.le]
 ·have h1:=mul_le_mul_of_nonneg_right hc (hz (-489/1000))
  rw[L83_m59 hn] at h1
  have h2:2*powN n (1/100+-489/1000)≤ powN n (-478/1000):=
   L83_m74 hn (by norm_num) (by norm_num)
  linarith only[h1,h2]
theorem L83_m117 (j:ℕ):
  log j.factorial≤(j:ℝ)*log j-j+1+log j:=by
 induction j with
 | zero=> norm_num
 | succ j ih=>
  by_cases hz:j=0
  ·subst j
   norm_num
  have hp:(0:ℝ)< j:=cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have ht:0<(j:ℝ)+1:=by linarith
  have hu:=mul_le_mul_of_nonneg_right
   (log_le_sub_one_of_pos (div_pos hp ht)) ht.le
  rw[log_div hp.ne' ht.ne',sub_mul ((j:ℝ)/(j+1)) 1,div_mul_cancel₀ _ ht.ne'] at hu
  rw[factorial_succ,cast_mul,cast_succ,log_mul ht.ne'
   (by exact_mod_cast Nat.factorial_ne_zero j)]
  linarith only[hu,ih]
theorem L83_m118 (j:ℕ) (hj:0< j):
  (j:ℝ)*log j-j≤ log j.factorial:=by
 have hp:(0:ℝ)< j:=cast_pos.mpr hj
 have hf:(0:ℝ)< j.factorial:=cast_pos.mpr (factorial_pos j)
 have he:=log_le_log (div_pos (pow_pos hp j) hf)
  (pow_div_factorial_le_exp (j:ℝ) hp.le j)
 rw[log_div (pow_pos hp j).ne' hf.ne',log_pow,log_exp] at he
 linarith
include hn h in
theorem L83_m119:
  (b:ℝ)*(log n-log b+1-2/10000)≤ log (n.choose b) ∧
   log (n.choose b)≤(b:ℝ)*(log n-log b+1):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨_,_,hu,hN⟩:=L83_m51 hn
 obtain ⟨h1,h2,_,h3,_⟩:=L83_m54 hn h
 have h4:=(L83_m56 hn h).1
 have hb:0<(b:ℝ):=cast_pos.mpr (L83_m64 hn h).1
 have hx:b< n:=by exact_mod_cast (show (b:ℝ)< n by linarith)
 have hd:=sub_pos.mpr (Nat.cast_lt.mpr hx:(b:ℝ)< n)
 have ht:=log_le_sub_one_of_pos (div_pos hp hd)
 rw[log_div hp.ne' hd.ne'] at ht
 have hv:(n:ℝ)/(n-b:ℝ)≤1+2/100000:=by
  apply (div_le_iff₀ hd).mpr
  linarith only[hN,h4,hl]
 have h5:log n-2/100000≤ log ((n:ℝ)-b):=by linarith only[ht,hv]
 have h6:1+log b≤(b:ℝ)*15/100000:=by
  rw[log_mul (by positivity) (by linarith only[(L83_m51 hn).1]:L n≠0)] at h3
  linarith only[h3,hu,h1,hl,log_two_lt_d9]
 have hf:(0:ℝ)< b.factorial:=cast_pos.mpr (factorial_pos _)
 have hc:(0:ℝ)< n.choose b:=cast_pos.mpr (choose_pos hx.le)
 have h7:((n:ℝ)-b)^b≤(n.choose b:ℝ)*b.factorial:=by
  rw[←cast_sub hx.le]
  exact_mod_cast (L83_m76 n b).1
 have h8:(n.choose b:ℝ)*b.factorial≤(n:ℝ)^b:=by exact_mod_cast (L83_m76 n b).2
 have h9:=log_le_log (pow_pos hd b) h7
 have h10:=log_le_log (mul_pos hc hf) h8
 rw[log_pow,log_mul hc.ne' hf.ne'] at h9 h10
 constructor
 ·linarith only[h9,mul_le_mul_of_nonneg_left h5 hb.le,h6,L83_m117 b,hb]
 ·linarith only[h10,L83_m118 b (cast_pos.mp hb)]
include hn h in
theorem L83_m120:
  28835/10000≤(b:ℝ)-g n+y∧(b:ℝ)-g n+y≤2887/1000:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨h1,h2,h3,h4,h5⟩:=L83_m54 hn h
 obtain ⟨hu,hv⟩:=L83_m119 hn h
 have hx:b< n:=by
  exact_mod_cast (show (b:ℝ)< n by linarith only[hl,(L83_m56 hn h).1,(L83_m51 hn).2.2.2])
 have hb:0<(b:ℝ):=cast_pos.mpr (L83_m64 hn h).1
 have he:L n*log 2=log n:=L83_m12 n
 have hD:d b*2=(b:ℝ)*(b-1:ℝ):=by
  have ht:=choose_succ_right_eq b 1
  rw[choose_one_right] at ht
  change b.choose 2*2=b*(b-1) at ht
  unfold d
  have hu:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw[cast_sub (L83_m64 hn h).1,cast_one]
  rw[←hu]
  exact_mod_cast ht
 have hlog:=congrArg log h.2.1
 unfold powN nu at hlog
 rw[log_mul (cast_pos.mpr (choose_pos hx.le)).ne'
  (by positivity),log_rpow (zero_lt_two:(0:ℝ)<2),log_rpow hp] at hlog
 let v:=(b:ℝ)-g n+y
 let E:=1+(log (2*L n)-log b)-log 2*v/2
 have hid:b*E=b*(log n-log b+1)-log (n.choose b) +
   (2*L n-b)*(1+y)*log 2/2:=by
  unfold E v g
  rw[log_mul (by positivity) (by linarith only[(L83_m51 hn).1]:L n≠0)]
  have hf:=div_mul_cancel₀ (2*log (L n)) L83_m11.ne'
  linarith only[hlog,congrArg (fun z=> z*log 2) hD,
   congrArg (fun z=> z*(1+y)) he,congrArg (fun z:ℝ=> z*b) he,congrArg (fun z:ℝ=> z*b) hf]
 have hA:0≤1+y:=by linarith only[h.2.2.1]
 have hB:(1+y)*log 2≤11/10:=by
  linarith only[mul_le_mul_of_nonneg_left log_two_lt_d9.le hA,h.2.2.2]
 have hC:0≤2*L n-b:=sub_nonneg.mpr h2
 have hE:0≤E:=by
  apply le_of_mul_le_mul_left _ hb
  linarith only[hid,hv,mul_nonneg (mul_nonneg hC hA) L83_m11.le]
 have hE':E≤5/10000:=by
  apply le_of_mul_le_mul_left _ hb
  linarith only[hid,hu,mul_le_mul_of_nonneg_left hB hC,h1,h3,hb]
 unfold E at hE hE'
 have hv0:0≤ v:=le_of_mul_le_mul_left
  (by linarith only[h4,hE']) L83_m11
 change 28835/10000≤ v∧v≤2887/1000
 constructor
 ·linarith only[h4,hE',mul_le_mul_of_nonneg_right log_two_lt_d9.le hv0]
 ·linarith only[h5,hE,mul_le_mul_of_nonneg_right log_two_gt_d9.le hv0]
include hn h hm u in
theorem L83_m121:
  (g n-g M)*log 2≤2*(log n-log M) ∧
   ((b-1:ℕ):ℝ)-g M≤2064/1000:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:=L83_m68 u
 have hN:(M:ℝ)≤ n:=cast_le.mpr u.params.2.1
 have hM1:1<(M:ℝ):=by linarith only[hM,hl,(L83_m51 hn).2.2.2]
 have hM0:0<(M:ℝ):=L83_m69 hn u
 have hlM:0<L M:=div_pos (log_pos hM1) L83_m11
 have hh:L M≤L n:=div_le_div_of_nonneg_right (log_le_log hM0 hN) L83_m11.le
 have ht:(g n-g M)*log 2≤2*(log n-log M):=by
  have hf (j:ℕ):L j*log 2=log j:=div_mul_cancel₀ _ L83_m11.ne'
  have he (j:ℕ):=div_mul_cancel₀ (2*log (L j)) L83_m11.ne'
  unfold g
  linarith only[hf n,hf M,he n,he M,log_le_log hlM hh]
 have hpad:0<1-pad y:=by linarith only[hm.2.1]
 have hv:=log_le_log (mul_pos hpad hp) (L83_m65 hm u)
 rw[log_mul hpad.ne' hp.ne'] at hv
 have hw:g n-g M≤ lam y:=by
  apply le_of_mul_le_mul_right _ L83_m11
  linarith only[ht,hv,(div_lt_iff₀ L83_m11).mp hm.2.2.1]
 refine ⟨ht,?_⟩
 rw[cast_sub (L83_m64 hn h).1,cast_one]
 linarith only[hw,(L83_m120 hn h).2,hm.2.2.2.1]
theorem L83_m122 (u:Batch n b k y H M K r):
  (b:ℝ)*k≤ b*(K:ℝ)+((n:ℝ)-M):=by
 obtain ⟨G,hg⟩:=u.he
 have hH:family b G=H:=by
  simpa only [fibers,fiber,mem_filter,mem_univ,true_and] using hg
 obtain ⟨X,hX⟩:=u.ne
 obtain ⟨hch,hM,hK⟩:=mem_filter.mp hX
 obtain ⟨hs,hd,_⟩:=mem_filter.mp (mem_filter.mp hch).1
 have hmin:b*X.card≤(unionV X).card:=by
  unfold unionV
  rw[card_biUnion (t:=id) hd]
  calc
   _=∑ _U∈X,b:=by simp [Nat.mul_comm]
   _≤_:=by
    apply sum_le_sum
    intro U hU
    change b≤U.card
    rcases mem_union.mp (mem_powerset.mp hs hU) with h1|h2
    ·rw[←hH] at h1
     exact (mem_filter.mp h1).2.1.ge
    ·exact (Nat.le_succ b).trans (mem_filter.mp h2).2.1.ge
 unfold leftV at hM
 rw[card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hM
 have hb:(unionV X).card≤ n:=by
  simpa using card_le_card (subset_univ (unionV X))
 have hmx:b*k+M≤ b*K+n:=by
  rw[←hK,Nat.mul_add]
  omega
 have hh:(b:ℝ)*k+M≤ b*(K:ℝ)+n:=by exact_mod_cast hmx
 linarith only[hh]
include hn h u in
theorem L83_m123:
  let x:=g n+2/10000
  let m:=M/(K:ℝ)
  0≤ x∧(n:ℝ)≤ x*(k+1:ℝ)∧2372/1000*b≤ m*(b-x) ∧
  x*m≤(M:ℝ)/10000:=by
 intro x m
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hs:5000≤ sqrt (L n):=by
  exact (le_sqrt (by norm_num) (le_trans (by positivity) (L83_m51 hn).1)).mpr
   ((by norm_num:(5000:ℝ)^2≤100000000000000000000).trans (L83_m50 hn).1)
 have hk:=(abs_le.mp u.hk.2.2).2
 rw[cast_succ] at hk
 have hk0:0<(k:ℝ)+1:=by positivity
 have hn':(n:ℝ)≤ x*(k+1:ℝ):=by
  apply (div_le_iff₀ hk0).mp
  unfold x
  linarith only[hk,one_div_le_one_div_of_le (by norm_num) hs]
 have hx:0≤ x:=by
  apply le_of_mul_le_mul_right _ hk0
  linarith only[hp,hn']
 have hb:=(L83_m54 hn h).1
 have hb':=(L83_m56 hn h).1
 have hu:2373/1000≤(b:ℝ)-x:=by
  unfold x
  linarith only[(L83_m120 hn h).1,h.2.2.2]
 obtain ⟨hc,hc'⟩:=u.params.2.2.2.2
 rw[cast_sub (L83_m64 hn h).1,cast_one] at hc hc'
 have hm:9999/10000*(b:ℝ)≤ m:=by
  unfold m
  linarith only[hc',hb,hl]
 have hm':m≤(b:ℝ):=by unfold m; linarith only[hc]
 refine ⟨hx,hn',?_,?_⟩
 ·linarith only[mul_le_mul hm hu (by norm_num) (by unfold m; positivity),hb,hl]
 ·have he:=pow_div_factorial_le_exp (log n) (by linarith) 3
  rw[exp_log hp] at he
  norm_num [Nat.factorial] at he
  have hM:=L83_m68 u
  have h3:=mul_le_mul_of_nonneg_right hl (sq_nonneg (log n))
  have h4:=mul_le_mul (show x≤5*log n by linarith only[hu,hb'])
   (hm'.trans hb') (show 0≤ m by unfold m; positivity) (by linarith only[hl])
  linarith only[he,hM,h3,h4,hp]
include hn h u in
theorem L83_m124:
  ((M:ℝ)/K-g n-3/10000)*M≤-(2372/1000)*((n:ℝ)-M):=by
 let x:=g n+2/10000
 let m:=M/(K:ℝ)
 obtain ⟨hx,hn',hp,hx'⟩:=L83_m123 hn h u
 have hb:0<(b:ℝ):=cast_pos.mpr (L83_m64 hn h).1
 have hK:0<(K:ℝ):=cast_pos.mpr u.params.2.2.1
 have hm:m*K=(M:ℝ):=div_mul_cancel₀ _ hK.ne'
 have hm0:0≤ m:=by unfold m; positivity
 have hc:(b:ℝ)*n≤ x*(b*K+((n:ℝ)-M)+b):=by
  unfold x
  linarith only[mul_le_mul_of_nonneg_left (L83_m122 u) hx,
   mul_le_mul_of_nonneg_left hn' hb.le]
 have hN:(M:ℝ)≤ n:=cast_le.mpr u.params.2.1
 apply le_of_mul_le_mul_left _ hb
 have h1:=mul_le_mul_of_nonneg_left hc hm0
 have h2:=congrArg (fun z:ℝ=> x*b*z) hm
 have h3:=mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hN)
 have h4:=mul_le_mul_of_nonneg_left hx' hb.le
 unfold x m at h1 h2
 linarith only[h1,h2,h3,h4]
include hn h hm u in
theorem L83_m125:
  (M:ℝ)/K-g M≤86/1000:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:=L83_m68 u
 have hM0:0<(M:ℝ):=L83_m69 hn u
 have hN:(M:ℝ)≤ n:=cast_le.mpr u.params.2.1
 have h1:=mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hp hM0)) hM0.le
 rw[log_div hp.ne' hM0.ne',sub_mul ((n:ℝ)/M) 1,div_mul_cancel₀ _ hM0.ne'] at h1
 have h2:=mul_le_mul_of_nonneg_right (L83_m121 hn h hm u).1 hM0.le
 have h3:=mul_le_mul_of_nonneg_right log_two_gt_d9.le (sub_nonneg.mpr hN)
 have h4:(g n-g M)*M≤2886/1000*((n:ℝ)-M):=by
  apply le_of_mul_le_mul_right _ L83_m11
  linarith only[h1,h2,h3,hN]
 have h5:(n:ℝ)-M≤166/1000*M:=by
  linarith only[L83_m65 hm u,mul_le_mul_of_nonneg_right hm.2.1 hp.le,hp]
 apply le_of_mul_le_mul_right _ hM0
 linarith only[h4,h5,L83_m124 hn h u,hM0]
include hn h hm cat u in
theorem L83_m126
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  (hr:R.card=M) (hv:V⊆P) (z:ℝ) (hl:1/50≤ z) (hu:z≤31/50):
  let m:=(M:ℝ)/K
  K*(z*log z)+log 2/2 *
    (K*(m-g M)*(1-z)+∑ U∈V,((U.card:ℝ)-m)) ≤
   -(15/1000)*K+log 2/2 *
    ((L n)^4*exp (10*sqrt (L n))+4*|((P \ V).card:ℝ)-K*z|):=
 L83_m90 cat u hp hr hv z hl hu (L83_m125 hn h hm u)
theorem L83_m127 {c j v:ℕ} (hj:1≤ j) (hv:j≤ v) (hc:v≤ c):
  log (v.choose j)+log (c.descFactorial j) ≤
   2*((c:ℝ)-j)*log c+j*log j-j+1+log j:=by
 have ha:1≤(c:ℝ):=by exact_mod_cast hj.trans (hv.trans hc)
 have hb:0<(c:ℝ):=by linarith
 have hh (i:ℕ) (hi:j≤ i) (hi':i≤ c):
   log (i.choose j)≤((c:ℝ)-j)*log c:=by
  have h1:(i.choose j:ℝ)≤(i:ℝ)^(i-j):=by
   rw[←Nat.choose_symm hi]
   exact_mod_cast choose_le_pow i (i-j)
  have h2:(i:ℝ)^(i-j)≤(c:ℝ)^(c-j):=
   (pow_le_pow_left₀ (cast_nonneg _) (show (i:ℝ)≤ c by exact_mod_cast hi') _).trans
    (pow_le_pow_right₀ ha (by omega))
  have h3:=log_le_log (cast_pos.mpr (choose_pos hi)) (h1.trans h2)
  rwa [log_pow,cast_sub (hi.trans hi')] at h3
 have hf:0<(j.factorial:ℝ):=cast_pos.mpr (factorial_pos j)
 have hg:0<(c.choose j:ℝ):=cast_pos.mpr (choose_pos (hv.trans hc))
 rw[descFactorial_eq_factorial_mul_choose,cast_mul,log_mul hf.ne' hg.ne']
 linarith only[hh v hv hc,hh c (hv.trans hc) le_rfl,L83_m117 j]
include hn h in
theorem L83_m128 {j:ℕ} (hj:j≤ b-1):
  d j*powN n (-45/100)≤1:=by
 have hh:=(cast_le.mpr hj).trans (L83_m86 hn h)
 have hd:=L83_m57 j
 have he:=hd.trans (pow_le_pow_left₀ (cast_nonneg _) hh 2)
 rw[sq,L83_m59 hn] at he
 refine (mul_le_mul_of_nonneg_right he
  (L83_m72 n (-45/100))).trans ?_
 rw[L83_m59 hn]
 exact (L83_m15 hn (by norm_num:(1:ℝ)/100+1/100+ -45/100≤0)).trans (rpow_zero _).le
include hn h hm u in
theorem L83_m129:
  let c:ℝ:=((b-1:ℕ):ℝ)
  4≤L M∧c≤2*L M∧1≤ log (L n)∧log c≤2*log (L n) ∧
   log K-c*log 2/2≤6*log (L n):=by
 intro c
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:=L83_m68 u
 have hN:(M:ℝ)≤ n:=cast_le.mpr u.params.2.1
 have hM0:0<(M:ℝ):=L83_m69 hn u
 have hL:=(L83_m51 hn).1
 have h4:=L83_m52
 have ht:4≤L M:=by
  rw[L,le_div_iff₀ L83_m11]
  have h1:0<(n:ℝ)/2:=by positivity
  have h2:=log_le_log h1 (show (n:ℝ)/2≤M by linarith)
  rw[log_div hp.ne' (by positivity)] at h2
  linarith only[h2,hl,log_two_lt_d9]
 have hc:=(L83_m121 hn h hm u).2
 have hx:4≤2*log (L M)/log 2:=by
  apply (le_div_iff₀ L83_m11).mpr
  linarith only[h4,log_le_log (by positivity) ht]
 have hu:1≤ log (L n):=by
  linarith only[h4,log_le_log (by positivity) hL,log_two_gt_d9]
 refine ⟨ht,by unfold g at hc; unfold c; linarith only[hc,hx],hu,?_,?_⟩
 ·have hp':0< c:=by
   unfold c
   exact cast_pos.mpr (L83_m70 hn u).2.2
  have h1:=log_le_log hp' (L83_m64 hn h).2.1
  rw[log_mul (by positivity) (by linarith only[hL]:L n≠0)] at h1
  linarith only[h1,hu,log_two_lt_d9]
 ·have hK:0<(K:ℝ):=cast_pos.mpr u.params.2.2.1
  have hk:(K:ℝ)≤ n:=by
   have hh:=(abs_le.mp u.params.2.2.2.1).1
   have hh':(1:ℝ)≤M/(K:ℝ):=by
    linarith only[hh,(abs_le.mp h.1).2,(L83_m54 hn h).1,hl]
   linarith only[(le_div_iff₀ hK).mp hh',hN]
  have hb:=(abs_le.mp h.1).1
  unfold g at hb
  have he:L n*log 2=log n:=L83_m12 n
  have hf:=div_mul_cancel₀ (2*log (L n)) L83_m11.ne'
  unfold c
  rw[cast_sub (L83_m64 hn h).1,cast_one]
  linarith only[he,hf,mul_le_mul_of_nonneg_right hb L83_m11.le,hu,
   log_two_lt_d9,log_le_log hK hk]
include hn h hm u in
theorem L83_m130 {j v:ℕ} (hj:1≤ j) (hv:j≤ v) (hc:v≤ b-1):
  let c:=b-1
  log (v.choose j)+log K+log (c.descFactorial j) +
   d j*(log 2+powN n (-45/100))-j*log M ≤
  -(j:ℝ)+log 2/2*j*(j-g M)+20*((c:ℝ)-j+1)*log (L n):=by
 intro c
 obtain ⟨hL,hcM,hlog,hh,hK⟩:=L83_m129 hn h hm u
 have hjc:(j:ℝ)≤ c:=by exact_mod_cast hv.trans hc
 have hj0:0<(j:ℝ):=cast_pos.mpr hj
 have h1:=log_le_log hj0 (hjc.trans hcM)
 rw[log_mul (by positivity) (by linarith only[hL]:L M≠0)] at h1
 have h2:=mul_le_mul_of_nonneg_left h1 hj0.le
 have h3:=mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hjc)
 have h4:=mul_le_mul_of_nonneg_left log_two_lt_d9.le (sub_nonneg.mpr hjc)
 have h5:=mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hjc)
 have h6:=log_le_log hj0 hjc
 have hD:d j*2=(j:ℝ)*(j-1:ℝ):=by
  have ht:=choose_succ_right_eq j 1
  rw[choose_one_right] at ht
  change j.choose 2*2=j*(j-1) at ht
  unfold d
  have he:((j-1:ℕ):ℝ)=(j:ℝ)-1:=by rw[cast_sub hj,cast_one]
  rw[←he]
  exact_mod_cast ht
 have he:L M*log 2=log M:=L83_m12 M
 have hf:=div_mul_cancel₀ (2*log (L M)) L83_m11.ne'
 unfold g
 unfold c at *
 linarith only[L83_m127 hj hv hc,L83_m128 hn h (hv.trans hc),hlog,hh,hK,
  h2,h3,h4,h5,h6,hjc,congrArg (fun z:ℝ=> z*j) he,congrArg (fun z:ℝ=> z*j) hf,
  congrArg (fun z:ℝ=> z*log 2) hD]
include hn h u in
theorem L83_m131:
  let m:=M/(K:ℝ)
  let E:=(L n)^4*exp (10*sqrt (L n))
  L n≤ m∧m≤2*L n∧(K:ℝ)≤M/10000000000 ∧
  K*log (L n)≤(M:ℝ)/10000000000∧m*E≤M/10000∧E≤M/10000:=by
 intro m E
 obtain ⟨hL,hL',hℓ,hs⟩:=L83_m50 hn
 have hK:0<(K:ℝ):=cast_pos.mpr u.params.2.2.1
 have hm:m*K=(M:ℝ):=div_mul_cancel₀ _ hK.ne'
 have hb:=(L83_m64 hn h).1
 obtain ⟨h1,h2⟩:=u.params.2.2.2.2
 rw[cast_sub hb,cast_one] at h1 h2
 have h3:=(L83_m53 hn).1
 have hm1:L n≤ m:=by
  unfold m
  linarith only[h2,hL,h3,(L83_m54 hn h).2.2.1]
 have hm2:m≤2*L n:=by
  unfold m
  linarith only[h1,(L83_m54 hn h).2.1]
 have h4:=mul_le_mul_of_nonneg_right hm1 hK.le
 have h5:=mul_le_mul_of_nonneg_right hL hK.le
 have h6:=mul_le_mul_of_nonneg_left hℓ hK.le
 have h7:0<L n:=by linarith
 have h8:100000*(L n)^5*exp (10*sqrt (L n))≤(n:ℝ):=by
  apply (log_le_log_iff (by positivity) (L83_m16 hn).1.1).mp
  rw[log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
   log_pow,log_exp]
  norm_num
  linarith only[hs,hL,hL',hℓ,log_le_self (by norm_num:(0:ℝ)≤100000)]
 have hM:=L83_m68 u
 have h9:0≤E:=by unfold E; positivity
 have h10:m*E≤(M:ℝ)/10000:=by
  have h11:=mul_le_mul_of_nonneg_right hm2 h9
  unfold E at h11 ⊢
  linarith only[h8,hM,h11,(L83_m16 hn).1.1]
 refine ⟨hm1,hm2,by linarith only[hm,h4,h5,hK],by linarith only[hm,h4,h6],h10,?_⟩
 linarith only[h10,mul_le_mul_of_nonneg_right (show 1≤ m by linarith) h9]
theorem L83_m132 (u:Batch n b k y H M K r)
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  (hv:V⊆P) (j:Block n→ℝ) (hj:∀ U∈V,j U≤U.card)
  (z:ℝ) (hz:∑ U∈V,j U=M*(1-z)):
  let m:=M/(K:ℝ)
  let c:ℝ:=((b-1:ℕ):ℝ)
  let w:=∑ U∈V,((U.card:ℝ)-j U)
  0≤ w∧(∑ U∈V,(c-j U+1))≤4*K+w ∧
  m*|((P \ V).card:ℝ)-K*z|≤3*K+w:=by
 intro m c w
 have hK:0<(K:ℝ):=cast_pos.mpr u.params.2.2.1
 have hm:m*K=(M:ℝ):=div_mul_cancel₀ _ hK.ne'
 have hm0:0≤ m:=by unfold m; positivity
 have hw:0≤ w:=sum_nonneg fun U hU=> sub_nonneg.mpr (hj U hU)
 have hsum:=L83_m28 hp hr u.params.2.2.1
 have hh:=L83_m24 hp
 have hcard:=hh.2.2.1
 have hV:(V.card:ℝ)≤K:=by exact_mod_cast (card_le_card hv).trans hcard.le
 have hs:∀ U∈P,0≤ c-(U.card:ℝ):=by
  intro U hU
  apply sub_nonneg.mpr
  unfold c
  exact_mod_cast (hh.2.2.2.1 U hU).2.2
 have h1:∑ U∈V,(c-(U.card:ℝ))≤∑ U∈P,(c-(U.card:ℝ)):=
  sum_le_sum_of_subset_of_nonneg hv (fun U hU _=> hs U hU)
 have h2:0≤∑ U∈V,(c-(U.card:ℝ)):=sum_nonneg fun U hU=> hs U (hv hU)
 have h3:=mul_le_mul_of_nonneg_right u.params.2.2.2.2.2 hK.le
 have h4:0≤ c-m:=by
  unfold c m
  linarith only[u.params.2.2.2.2.1]
 have h5:=mul_le_mul_of_nonneg_left hV h4
 have h6:=mul_nonneg h4 (cast_nonneg (α:=ℝ) V.card)
 have h7:((P \ V).card:ℝ)=(K:ℝ)-V.card:=by
  rw[card_sdiff_of_subset hv,hcard,cast_sub (by exact_mod_cast hV)]
 change (c-m)*(K:ℝ)≤3*K at h3
 change (∑ U∈P,((U.card:ℝ)-m))=0 at hsum
 simp only[sum_sub_distrib,sum_const,nsmul_eq_mul,hcard] at hsum h1 h2
 refine ⟨hw,?_,?_⟩
 ·unfold w
  rw[sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
  simp only[sum_const,nsmul_eq_mul]
  linarith only[hsum,h1,h3,hV]
 ·rw[←abs_of_nonneg hm0,←abs_mul,h7]
  have h8:=congrArg (fun t:ℝ=> t*z) hm
  unfold w
  rw[sum_sub_distrib]
  apply abs_le.mpr
  constructor
  ·linarith only[hsum,h1,h3,h6,hz,h8,hm]
  ·unfold w at hw
   rw[sum_sub_distrib] at hw
   linarith only[hw,h2,h3,h5,hz,h8,hm]
include hn h hm u in
theorem L83_m133
  {w a f:ℝ} (hw:0≤ w) (ha:M/(K:ℝ)*a≤3*K+w) (hf:f≤4*K+w):
  let E:=(L n)^4*exp (10*sqrt (L n))
  log 2/2*(M/(K:ℝ)*(E+4*a)+4*(K*exp (3/4)+E) +
    (10*sqrt (L n)-3/2*L n)*w)+20*f*log (L n)≤M/1000:=by
 intro E
 obtain ⟨hL,_,hℓ,hs⟩:=L83_m50 hn
 obtain ⟨_,_,hK,hK',hE,hE'⟩:=L83_m131 hn h u
 have hl:=(L83_m129 hn h hm u).2.2.1
 have h0:0≤ log 2/2:=(half_pos L83_m11).le
 have h1:exp (3/4)≤3:=by
  linarith only[exp_le_exp.mpr (by norm_num:(3:ℝ)/4≤1),exp_one_lt_d9]
 have h2:M/(K:ℝ)*(E+4*a)+4*(K*exp (3/4)+E) +
   (10*sqrt (L n)-3/2*L n)*w≤M/1000-L n*w:=by
  unfold E
  linarith only[hw,hE,hE',ha,hK,mul_le_mul_of_nonneg_right hs hw,
   mul_le_mul_of_nonneg_right hL hw,mul_le_mul_of_nonneg_left h1 (cast_nonneg (α:=ℝ) K),
   cast_nonneg (α:=ℝ) M]
 have h3:=mul_le_mul_of_nonneg_right hf (show 0≤ log (L n) by linarith only[hl])
 have h4:0≤L n*w:=mul_nonneg (by linarith) hw
 linarith only[h3,hK',mul_le_mul_of_nonneg_right hℓ hw,
  mul_le_mul_of_nonneg_left h2 h0,mul_le_mul_of_nonneg_right log_two_gt_d9.le h4,
  mul_le_mul_of_nonneg_right log_two_lt_d9.le (cast_nonneg (α:=ℝ) M),
  h4,cast_nonneg (α:=ℝ) M]
include hn h hm cat u in
theorem L83_m134
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  (hv:V⊆P) (j:Block n→ℝ) (hj:∀ U∈V,3/2*L n≤ j U∧j U≤U.card)
  (z:ℝ) (hz:∑ U∈V,j U=M*(1-z)) (hl:1/50≤ z) (hu:z≤31/50):
  let c:ℝ:=((b-1:ℕ):ℝ)
  M*(z*log z)+log 2/2*(∑ U∈V,j U*(j U-g M)) +
   20*(∑ U∈V,(c-j U+1))*log (L n)≤-(14/1000)*M:=by
 intro c
 let m:=M/(K:ℝ)
 have hK:0<(K:ℝ):=cast_pos.mpr u.params.2.2.1
 have h0:0≤ log 2/2:=(half_pos L83_m11).le
 have hm0:0≤ m:=by unfold m; positivity
 have he:m*K=(M:ℝ):=div_mul_cancel₀ _ hK.ne'
 obtain ⟨hw,hf,ha⟩:=L83_m132 u hp hr hv j (fun U hU=>(hj U hU).2) z hz
 have h1:=L83_m133 hn h hm u hw ha hf
 have h2:=mul_le_mul_of_nonneg_left (L83_m89 cat u hp hv j hj) h0
 rw[hz] at h2
 have h3:=mul_le_mul_of_nonneg_left (L83_m126 hn h hm cat u hp hr hv z hl hu) hm0
 have h4:=congrArg (fun t:ℝ=> t*(z*log z)) he
 have h5:=congrArg (fun t:ℝ=> log 2/2*(t*(m-g M)*(1-z))) he
 unfold m at h3 h4 h5 he
 unfold c
 linarith only[h1,h2,h3,h4,h5,he]
include hn h hm u in
theorem L83_m135
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  (hv:V⊆P) (j:Block n→ℝ) (hj:∀ U∈V,3/2*L n≤ j U∧j U≤U.card)
  (v:ℝ) (hz:∑ U∈V,j U=M*v) (hl:1/200000≤ v) (hu:v≤38/100):
  let c:ℝ:=((b-1:ℕ):ℝ)
  M*((1-v)*log (1-v))+log 2/2*(∑ U∈V,j U*(j U-g M)) +
   20*(∑ U∈V,(c-j U+1))*log (L n)≤-(2/10000000)*M:=by
 intro c
 obtain ⟨hL,_,hℓ,_⟩:=L83_m50 hn
 have hK:=(L83_m131 hn h u).2.2.2.1
 have hl':=(L83_m129 hn h hm u).2.2.1
 have hc:c-g M≤2064/1000:=(L83_m121 hn h hm u).2
 have h1 (U:Block n) (hU:U∈V):j U*(j U-g M) ≤
   2064/1000*j U-L n*(c-j U):=by
  obtain ⟨hj1,hj2⟩:=hj U hU
  have hu':(U.card:ℝ)≤ c:=by
   unfold c
   exact_mod_cast ((L83_m24 hp).2.2.2.1 U (hv hU)).2.2
  linarith only[mul_le_mul_of_nonneg_left hc (show 0≤ j U by linarith),
   mul_nonneg (show 0≤ j U-L n by linarith) (show 0≤ c-j U by linarith)]
 have h2:=sum_le_sum h1
 rw[sum_sub_distrib,←mul_sum,←mul_sum,hz] at h2
 have h3:0≤∑ U∈V,(c-j U):=by
  apply sum_nonneg
  intro U hU
  apply sub_nonneg.mpr
  refine (hj U hU).2.trans ?_
  unfold c
  exact_mod_cast ((L83_m24 hp).2.2.2.1 U (hv hU)).2.2
 have h4:(V.card:ℝ)≤K:=by
  exact_mod_cast (card_le_card hv).trans (L83_m24 hp).2.2.1.le
 have h5:=mul_le_mul_of_nonneg_right h4 (show 0≤ log (L n) by linarith)
 have hM:=cast_nonneg (α:=ℝ) M
 have hv0:0≤ v:=by linarith
 have h6:=mul_le_mul_of_nonneg_left h2
  (show 0≤ log 2/2 from (half_pos L83_m11).le)
 have h7:=mul_le_mul_of_nonneg_right log_two_lt_d9.le (mul_nonneg hM hv0)
 have h8:=mul_le_mul_of_nonneg_right log_two_gt_d9.le
  (mul_nonneg (show 0≤L n by linarith) h3)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul]
 linarith only[hK,h5,h6,h7,h8,mul_le_mul_of_nonneg_right hℓ h3,
  mul_nonneg (show 0≤L n by linarith) h3,mul_le_mul_of_nonneg_left (L83_m8 hv0 hu) hM,
  mul_le_mul_of_nonneg_left hl hM,hM]
include hn h hm cat u in
theorem L83_m136
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  (hv:V⊆P) (j:Block n→ℕ) (hj:∀ U∈V,3/2*L n≤(j U:ℝ)∧j U≤U.card)
  (v:ℝ) (hz:∑ U∈V,(j U:ℝ)=M*v) (hl:1/200000≤ v) (hu:v≤98/100):
  M*(v+(1-v)*log (1-v))+(∑ U∈V,
   (log (U.card.choose (j U))+log K+log ((b-1:ℕ).descFactorial (j U)) +
    d (j U)*(log 2+powN n (-45/100))-j U*log M))≤-(2/10000000)*M:=by
 let c:ℝ:=((b-1:ℕ):ℝ)
 let J:=fun U=>(j U:ℝ)
 have hj' (U:Block n) (hU:U∈V):3/2*L n≤J U∧J U≤U.card:=
  ⟨(hj U hU).1,by unfold J; exact_mod_cast (hj U hU).2⟩
 have h1 (U:Block n) (hU:U∈V):
   log (U.card.choose (j U))+log K+log ((b-1:ℕ).descFactorial (j U)) +
    d (j U)*(log 2+powN n (-45/100))-j U*log M ≤
   -J U+log 2/2*(J U*(J U-g M))+20*(c-J U+1)*log (L n):=by
  have hj1:1≤ j U:=by
   exact_mod_cast (show (1:ℝ)≤ j U by linarith only[(hj U hU).1,(L83_m51 hn).1])
  have hj2:U.card≤ b-1:=by
   exact ((L83_m24 hp).2.2.2.1 U (hv hU)).2.2
  unfold J c
  linarith only[L83_m130 hn h hm u hj1 (hj U hU).2 hj2]
 have h2:=sum_le_sum h1
 rw[sum_add_distrib,sum_add_distrib,sum_neg_distrib,←mul_sum,
  ←sum_mul,←mul_sum] at h2
 change (∑ U∈V,J U)=M*v at hz
 rw[hz] at h2
 rcases le_total v (38/100) with h3|h3
 ·have h4:=L83_m135 hn h hm u hp hv J hj' v hz hl h3
  unfold c at h2
  linarith only[h2,h4]
 ·have h4:=L83_m134 hn h hm cat u hp hr hv J hj' (1-v) (by linarith only[hz])
   (by linarith) (by linarith)
  unfold c at h2
  linarith only[h2,h4,cast_nonneg (α:=ℝ) M]
theorem L83_m137 {U:Block n} (hU:U∈ordinary b H):
  U∈(univ:Block n).powersetCard b ∧
  fair (free H U)≤2*(2:ℝ)^(-d b):=by
 obtain ⟨ha,hh⟩:=mem_sdiff.mp hU
 have hu:=(mem_sdiff.mp ha).1
 have he:=(mem_powersetCard.mp hu).2
 have h1:¬ 2≤(pairs U∩inside H).card:=
  fun h=> hh (mem_filter.mpr ⟨ha,h⟩)
 have h2:(b.choose 2)≤(free H U).card+1:=by
  have hc:=card_sdiff_add_card_inter (pairs U) (inside H)
  have ht:(pairs U).card=b.choose 2:=by rw[pairs,card_powersetCard,he]
  unfold free
  omega
 have h3:=pow_le_pow_right₀ (one_le_two:(1:ℝ)≤2) h2
 rw[pow_succ] at h3
 refine ⟨hu,?_⟩
 unfold fair pwr d
 rw[rpow_neg (zero_le_two:(0:ℝ)≤2),rpow_natCast]
 have h4:=one_div_le_one_div_of_le (by positivity) h3
 calc
  _=2*(1/((2:ℝ)^(free H U).card*2)):=by field_simp
  _≤2*(1/((2:ℝ)^(b.choose 2))):=mul_le_mul_of_nonneg_left h4 (by norm_num)
  _=_:=by rw[one_div]
theorem L83_m138 (b:ℕ) (H:Fam n) {e:Block n} (he:e.card=2):
  0≤ localTheta b H e∧localTheta b H e≤2*theta n b:=by
 constructor
 ·unfold localTheta
  apply sum_nonneg
  intro U _
  unfold fair pwr
  positivity
 let A:=(ordinary b H).filter fun U=> e∈free H U
 let T:Block n:=univ
 let w:=fun U:Block n=> if e⊆U then (1:ℝ) else 0
 have h1:A⊆T.powersetCard b:=by
  intro U hU
  exact (L83_m137 (mem_filter.mp hU).1).1
 have h2:(∑ U∈T.powersetCard b,w U) =
   (n.choose b:ℝ)*((b.choose 2:ℝ)/n.choose 2):=by
  unfold T w
  rw[L83_m98 (subset_univ e) b,he,card_powersetCard,
   card_univ,Fintype.card_fin]
 calc
  _≤∑ U∈A,(2*(2:ℝ)^(-d b))*w U:=by
   apply sum_le_sum
   intro U hU
   obtain ⟨ha,hb⟩:=mem_filter.mp hU
   have hc:=(mem_powersetCard.mp (mem_sdiff.mp hb).1).1
   rw[show w U=1 from if_pos hc,mul_one]
   exact (L83_m137 ha).2
  _≤∑ U∈T.powersetCard b,(2*(2:ℝ)^(-d b))*w U:=by
   apply sum_le_sum_of_subset_of_nonneg h1
   intro U _ _
   unfold w
   split <;> positivity
  _=2*theta n b:=by
   rw[←mul_sum,h2]
   unfold theta nu d
   ring
include hn h in
theorem L83_m139:
  0≤ theta n b∧3*theta n b≤ powN n (-489/1000):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 obtain ⟨hb,hd,hb'⟩:=L83_m56 hn h
 have hx:=L83_m58 hn h
 have h3:0≤ nu n b:=by unfold nu; positivity
 have h4:=mul_le_mul_of_nonneg_left hx h3
 rw[h.2.1,L83_m59 hn] at h4
 have h5:=L83_m15 hn (show 1+y+1/1000≤-489/1000+2 by linarith only[h.2.2.2])
 rw[←L83_m59 hn (-489/1000) 2,show powN n 2=(n:ℝ)^2 from rpow_two _] at h5
 have h6:=mul_le_mul_of_nonneg_left hb'
  (L83_m72 n (-489/1000))
 unfold theta
 refine ⟨div_nonneg (mul_nonneg h3 (cast_nonneg _)) hd.le,?_⟩
 rw[←mul_div_assoc,div_le_iff₀ hd,h.2.1]
 linarith only[h4,h5,h6]
include hn h in
theorem L83_m140 (H:Fam n) {e:Block n}
  (he:e.card=2):
  0≤ penalty b H e∧penalty b H e≤ powN n (-489/1000):=by
 obtain ⟨h1,h2⟩:=L83_m138 b H he
 obtain ⟨h3,h4⟩:=L83_m139 hn h
 have hb:2≤ b:=by
  exact_mod_cast (show (2:ℝ)≤ b by linarith only[(L83_m54 hn h).1,(L83_m16 hn).1.2])
 have hd:1≤ d b:=by
  unfold d
  exact_mod_cast (show 1≤ b.choose 2 from choose_pos hb)
 have h5:1-(d b-1)*theta n b≤1:=
  sub_le_self _ (mul_nonneg (sub_nonneg.mpr hd) h3)
 have h6:powN n (-489/1000)≤1:=
  (L83_m15 hn (by norm_num:(-489:ℝ)/1000≤0)).trans (rpow_zero _).le
 have h7:=mul_le_mul_of_nonneg_left (show theta n b≤1 by linarith) h3
 unfold penalty
 constructor
 ·exact add_nonneg (mul_nonneg h1 (sub_nonneg.mpr (L83_m61 hn h)))
   (div_nonneg (sq_nonneg _) zero_le_two)
 ·linarith only[mul_le_mul_of_nonneg_left h5 h1,h7,h2,h3,h4]
theorem L83_m141 (b:ℕ) (H P:Fam n) (hc:capOK H P):
  partWeight b H P=exp (Ipair H P*log 2 -
   ∑ e∈inside P,if e∈inside H then (0:ℝ) else penalty b H e):=by
 have hh:Ipair H P*log 2 =
   ∑ e∈inside P,if e∈inside H then log 2 else 0:=by
  rw[←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,
   Ipair,inter_comm]
 rw[partWeight,if_pos hc,hh,←sum_sub_distrib,exp_sum]
 apply prod_congr rfl
 intro e _
 by_cases he:e∈inside H
 ·rw[if_pos he,if_pos he,if_pos he,sub_zero,exp_log (by positivity)]
 ·rw[if_neg he,if_neg he,if_neg he,zero_sub]
include hn h in
theorem L83_m142 (H P Q:Fam n)
  (hc:(inside Q \ inside P).card≤2*(b-1)):
  let g:=fun e=> if e∈inside H then (0:ℝ) else penalty b H e
  (∑ e∈inside Q,g e)≤(∑ e∈inside P,g e) +
   2*((b-1:ℕ):ℝ)*powN n (-489/1000):=by
 intro g
 let S:=inside Q∩inside P
 have h1 (U:Fam n) (e:Block n) (he:e∈inside U):
   0≤ g e∧g e≤ powN n (-489/1000):=by
  obtain ⟨_,_,hv⟩:=mem_biUnion.mp he
  unfold g
  split
  ·exact ⟨le_rfl,rpow_nonneg (cast_nonneg _) _⟩
  ·exact L83_m140 hn h H (mem_powersetCard.mp hv).2
 have h2:(∑ e∈S,g e)≤∑ e∈inside P,g e:=
  sum_le_sum_of_subset_of_nonneg inter_subset_right (fun e he _=>(h1 P e he).1)
 have h3:inside Q \ S=inside Q \ inside P:=by
  ext e
  simp only[S,Finset.mem_sdiff,mem_inter]
  tauto
 have h4:=sum_sdiff (f:=g) (show S⊆inside Q from inter_subset_left)
 rw[h3] at h4
 have h5:(∑ e∈inside Q \ inside P,g e)≤2*((b-1:ℕ):ℝ)*powN n (-489/1000):=by
  calc
   _≤∑ _e∈inside Q \ inside P,powN n (-489/1000):=
    sum_le_sum (fun e he=>(h1 Q e (mem_sdiff.mp he).1).2)
   _≤_:=by
    rw[sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (rpow_nonneg (cast_nonneg _) _)
 linarith only[h2,h4,h5]
include hn h in
theorem L83_m143 (H P Q:Fam n)
  (hc:(inside Q \ inside P).card≤2*(b-1)) (hq:capOK H Q)
  (i:ℕ) (hi:Ipair H P≤Ipair H Q+i):
  partWeight b H P≤(2:ℝ)^i*exp (2*((b-1:ℕ):ℝ)*powN n (-489/1000)) *
   partWeight b H Q:=by
 rw[L83_m141 b H Q hq]
 by_cases hp:capOK H P
 ·rw[L83_m141 b H P hp,←exp_log (by positivity:(0:ℝ)<2^i),
   log_pow,←exp_add,←exp_add,exp_le_exp]
  linarith only[L83_m142 hn h H P Q hc,mul_le_mul_of_nonneg_right hi
   (L83_m11.le:0≤ log 2)]
 ·rw[partWeight,if_neg hp]
  positivity
theorem L83_m144 {Q:Fam n} {c:ℕ} (hd:disj Q) (hs:∀ U∈Q,U.card≤ c)
  (T:Block n) (x:Fin n):
  (inside Q∩pairs (insert x T)).card≤(inside Q∩pairs T).card+c:=by
 by_cases hT:T.Nonempty
 ·obtain ⟨z,hz⟩:=hT
  have hh:=L83_m102 hd hs 1 0 (by norm_num) le_rfl T x z
  dsimp only at hh
  rw[insert_eq_of_mem hz] at hh
  simp only[one_mul,zero_mul,add_zero] at hh
  exact_mod_cast hh
 ·have ht:T=∅:=not_nonempty_iff_eq_empty.mp hT
  have h1:pairs (insert x T)=∅:=by
   apply card_eq_zero.mp
   rw[pairs,card_powersetCard,ht]
   simp
  rw[h1]
  simp
abbrev L83_m145 (Q:Fam n) (x z:Fin n):=
 Q.map (Equiv.swap x z).finsetCongr.toEmbedding
theorem L83_m146 {Q P:Fam n} {c:ℕ} (hd:disj Q) (hs:∀ U∈Q,U.card≤ c)
  (x y:Fin n) (hq:Q=L83_m145 P x y):
  (inside Q \ inside P).card≤2*c:=by
 let T:Block n:=univ
 let S:=(T.erase x).erase y
 have h1:inside Q∩pairs T=inside Q:=by
  apply inter_eq_left.mpr
  intro e he
  obtain ⟨_,_,hU⟩:=mem_biUnion.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hU).2⟩
 have h2:=L83_m144 hd hs (T.erase x) x
 rw[insert_erase (show x∈T from mem_univ _),h1] at h2
 have h3:(inside Q∩pairs (T.erase x)).card≤(inside Q∩pairs S).card+c:=by
  by_cases hy:y∈T.erase x
  ·have hh:=L83_m144 hd hs S y
   unfold S at hh ⊢
   rwa [insert_erase hy] at hh
  ·unfold S
   rw[erase_eq_of_notMem hy]
   omega
 have h4:inside Q∩pairs S⊆inside Q∩inside P:=by
  intro e he
  obtain ⟨heQ,heS⟩:=mem_inter.mp he
  refine mem_inter.mpr ⟨heQ,?_⟩
  rw[hq] at heQ
  obtain ⟨U,hU,hUe⟩:=mem_biUnion.mp heQ
  obtain ⟨V,hV,rfl⟩:=mem_map.mp hU
  obtain ⟨hsub,hsize⟩:=mem_powersetCard.mp hUe
  refine mem_biUnion.mpr ⟨V,hV,mem_powersetCard.mpr ⟨?_,hsize⟩⟩
  intro z hz
  obtain ⟨hy,hz'⟩:=mem_erase.mp ((mem_powersetCard.mp heS).1 hz)
  have hx:=(mem_erase.mp hz').1
  have hmem:z∈V.map (Equiv.swap x y).toEmbedding:=hsub hz
  have hmem':Equiv.swap x y z∈V:=mem_map_equiv.mp hmem
  rwa [Equiv.swap_apply_of_ne_of_ne hx hy] at hmem'
 have h5:=card_le_card h4
 have h6:=card_sdiff_add_card_inter (inside Q) (inside P)
 omega
include hn u in
theorem L83_m147:
  powN n (56/100)≤(M:ℝ)/10000000:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hM:=L83_m68 u
 have h2:20000000*powN n (56/100)≤ powN n 1:=
  L83_m74 hn (by norm_num) (by norm_num)
 rw[show powN n 1=n from rpow_one _] at h2
 linarith only[h2,hM,hp]
include hn h hm u in
theorem L83_m148 (ha:Normal b H M K r)
  (R:Block n) (P:Fam n) {X:Fam n} (hx:X∈retained b k y H M K)
  (E:Finset (Fam n)) (had:∀ Q∈E,admB b H Q)
  (hcnt:(∑ Q∈E,exp (Ipair P Q*(log 2+powN n (-45/100)))) ≤
   exp (-(M:ℝ)/10000000)*(shapes (leftV X) K (b-1) r).card):
  let c:=b-1
  let a:=edgesIn c r/d M
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  let l:=(R∩leftV X).card
  let D:=a^2*d l+q^2*nu l c
  let t:=log 2+powN n (-45/100)
  (∑ Q∈E,partWeight b H Q*exp (Ipair P Q*t+D)) ≤
   powN n (-1/100)*∑ Q∈shapes (leftV X) K c r,partWeight b H Q:=by
 intro c a q l D t
 let C:=a*powN n (109/100)+powN n (7/100)
 let A:=shapes (leftV X) K c r
 have hp:=(L83_m16 hn).1.1
 have hs:=(L83_m16 hn).2.1
 have ht:0≤ t:=add_nonneg L83_m11.le (rpow_nonneg hp.le _)
 have h1:powN n (55/100)+D+(-(M:ℝ)/10000000)≤ log n*(-1/100)+-C:=by
  have h2:=L83_m87 hn h hm u R hx
  have h3:0≤(c:ℝ)*powN n (23/100)*t:=
   mul_nonneg (mul_nonneg (cast_nonneg _) (rpow_nonneg hp.le _)) ht
  dsimp only[C,D,q,a,l,t,c] at h3 ⊢
  linarith only[h2,h3,L83_m147 hn u]
 calc
  _≤ exp (powN n (55/100)+D)*∑ Q∈E,exp (Ipair P Q*t):=by
   rw[mul_sum]
   apply sum_le_sum
   intro Q hQ
   rw[exp_add (Ipair P Q*t) D,exp_add (powN n (55/100)) D]
   refine le_trans (mul_le_mul_of_nonneg_right (L83_m44 (had Q hQ) (L83_m61 hn h))
    (by positivity)) ?_
   exact le_of_eq (by ac_rfl)
  _≤ exp (powN n (55/100)+D)*(exp (-(M:ℝ)/10000000)*A.card):=
   mul_le_mul_of_nonneg_left hcnt (exp_pos _).le
  _≤ powN n (-1/100)*((A.card:ℝ)*exp (-C)):=by
   rw[←mul_assoc,←exp_add,mul_comm (A.card:ℝ),←mul_assoc]
   apply mul_le_mul_of_nonneg_right _ (cast_nonneg _)
   rw[show powN n (-1/100)=exp (log n*(-1/100)) from
    rpow_def_of_pos hp _,←exp_add]
   exact exp_le_exp.mpr h1
  _≤_:=mul_le_mul_of_nonneg_left (L83_m45 ha hx) hs
theorem L83_m149 {T:Block n} {Q:Fam n} {c:ℕ}
  (hq:Q∈shapes T K c r) (x:Fin n):
  let C:=univ.filter fun v=>∃ U∈Q,x∈U∧v∈U
  C.card≤ c∧(x∈T→ x∈C):=by
 intro C
 obtain ⟨hd,he,_,hs,_⟩:=L83_m24 hq
 by_cases hx:x∈T
 ·rw[←he] at hx
  obtain ⟨U,hu,hx⟩:=mem_biUnion.mp hx
  have hsub:C⊆U:=by
   intro v hv
   obtain ⟨V,hv',h₁,h₂⟩:=(mem_filter.mp hv).2
   rwa [L83_m39 hd hu hv' hx h₁]
  exact ⟨(card_le_card hsub).trans (hs U hu).2.2,
   fun _=> mem_filter.mpr ⟨mem_univ _,U,hu,hx,hx⟩⟩
 ·have he':C=∅:=by
   apply eq_empty_iff_forall_notMem.mpr
   intro v hv
   obtain ⟨U,hu,h₁,_⟩:=(mem_filter.mp hv).2
   exact hx ((hs U hu).1 h₁)
  simp [he',hx]
theorem L83_m150 {α β:Type} [DecidableEq β] (A:Finset α)
  (B:α→Finset β) (t:ℝ) (h:∀ v∈A,((B v).card:ℝ)≤ t):
  ((A.biUnion B).card:ℝ)≤A.card*t:=by
 have h1:=card_biUnion_le (s:=A) (t:=B)
 refine (cast_le.mpr h1).trans ?_
 rw[cast_sum]
 simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
include hn h u in
theorem L83_m151
  (x:Fin n):
  let D:=((inside H).filter fun e=> x∈e).biUnion id
  (D.card:ℝ)≤2*powN n (5101/10000):=by
 intro D
 have h0:max 0 y+1/10000≤5101/10000:=by
  rcases max_choice (0:ℝ) y with he|he <;> linarith only[he,h.2.2.2]
 have h1:=(u.hg.1.1 x).trans (L83_m15 hn h0)
 rw[show num (inside H) (fun e=> x∈e)=(((inside H).filter fun e=> x∈e).card:ℝ) by
  unfold num
  congr 2
  ext e
  simp] at h1
 refine (L83_m150 _ _ 2 ?_).trans ((mul_le_mul_of_nonneg_right h1 (zero_le_two:(0:ℝ)≤2)).trans_eq (mul_comm _ _))
 intro e he
 obtain ⟨V,_,hv⟩:=mem_biUnion.mp (mem_filter.mp he).1
 simp [(mem_powersetCard.mp hv).2]
theorem L83_m152 {T:Block n} {x z:Fin n} (hx:x∈T) (hz:z∈T):
  T.map (Equiv.swap x z).toEmbedding=T:=by
 ext v
 rw[mem_map_equiv]
 by_cases h₁:v=x
 ·subst v
  simp [hx,hz]
 by_cases h₂:v=z
 ·subst v
  simp [hx,hz]
 simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
theorem L83_m153 {T:Block n} {x z:Fin n} (hx:x∈T) (hz:z∈T)
  (K c:ℕ) (r:Profile) (f:Fam n→ℝ):
  (∑ Q∈shapes T K c r,f (L83_m145 Q x z)) =
   ∑ Q∈shapes T K c r,f Q:=by
 let e:=Equiv.swap x z
 let s:=fun Q:Fam n=>Q.map e.finsetCongr.toEmbedding
 have hm (Q:Fam n) (hq:Q∈shapes T K c r):s Q∈shapes T K c r:=
  L83_m105 hq e (L83_m152 hx hz)
 have he (Q:Fam n):s (s Q)=Q:=by
  ext U
  unfold s
  rw[mem_map_equiv,mem_map_equiv]
  have hU:e.finsetCongr.symm (e.finsetCongr.symm U)=U:=by
   ext v
   simp [e,mem_map_equiv]
  rw[hU]
 exact sum_bij' (fun Q _=> s Q) (fun Q _=> s Q)
  hm hm (fun Q _=> he Q) (fun Q _=> he Q) (fun _ _=> rfl)
abbrev L83_m154 (H:Fam n) (a:Fin n):=
 ((inside H).filter fun e=> a∈e).biUnion id
include hn h u in
theorem L83_m155
  {T:Block n} {Q:Fam n} (hq:Q∈shapes T K (b-1) r) (x:Fin n):
  let C:=fun a:Fin n=> univ.filter fun v=>∃ U∈Q,a∈U∧v∈U
  let D:=L83_m154 H
  let B:=C x∪(D x).biUnion C∪(C x).biUnion D
  (B.card:ℝ)≤5*((b-1:ℕ):ℝ)*(1+powN n (5101/10000)):=by
 intro C D B
 let Δ:=powN n (5101/10000)
 let c:ℝ:=((b-1:ℕ):ℝ)
 have hc (v:Fin n):((C v).card:ℝ)≤ c:=cast_le.mpr (L83_m149 hq v).1
 have hd (v:Fin n):((D v).card:ℝ)≤2*Δ:=L83_m151 hn h u v
 have he:0≤Δ:=rpow_nonneg (cast_nonneg _) _
 have hf:0≤ c:=cast_nonneg _
 have h1:=(L83_m150 (D x) C c (fun v _=> hc v)).trans
  (mul_le_mul_of_nonneg_right (hd x) hf)
 have h2:=(L83_m150 (C x) D (2*Δ) (fun v _=> hd v)).trans
  (mul_le_mul_of_nonneg_right (hc x) (by positivity))
 have h3:(B.card:ℝ)≤(C x).card+((D x).biUnion C).card+((C x).biUnion D).card:=by
  exact_mod_cast (card_union_le _ _).trans
   (Nat.add_le_add_right (card_union_le _ _) _)
 change _≤5*c*(1+Δ)
 linarith only[h3,h1,h2,hc x,hf,mul_nonneg hf he]
theorem L83_m156 {e:Block n} (he:e.card=2) {x:Fin n} (hx:x∈e):
  ∃ v∈e,v≠x∧∀ w∈e,w=x∨w=v:=by
 have hc:(e.erase x).card=1:=by rw[card_erase_of_mem hx,he]
 obtain ⟨v,hv⟩:=card_eq_one.mp hc
 obtain ⟨hne,hm⟩:=mem_erase.mp (show v∈e.erase x by rw[hv]; simp)
 refine ⟨v,hm,hne,fun w hw=> or_iff_not_imp_left.mpr fun hw'=>?_⟩
 have h':=mem_erase.mpr ⟨hw',hw⟩
 rwa [hv,mem_singleton] at h'
theorem L83_m157 {Q:Fam n} {U:Block n} (hu:U∈Q) (x z:Fin n)
  (hz:¬ ∃ V∈Q,x∈V∧z∈V)
  (h₁:∀ v:Fin n,∀ e∈inside H,x∈e→ v∈e→ v∈U→ z∉U)
  (h₂:∀ v∈U,∀ e∈inside H,v∈e→ z∈e→ x∉U):
  pairs (U.map (Equiv.swap x z).toEmbedding)∩inside H⊆pairs U∩inside H:=by
 intro e he
 obtain ⟨he,hf⟩:=mem_inter.mp he
 obtain ⟨hs,hc⟩:=mem_powersetCard.mp he
 have hm (v) (hv:v∈e):Equiv.swap x z v∈U:=mem_map_equiv.mp (hs hv)
 have hx:x∉e:=by
  intro hx
  have hzu:=hm x hx
  rw[Equiv.swap_apply_left] at hzu
  obtain ⟨v,hv,hne,_⟩:=L83_m156 hc hx
  have hh:=hm v hv
  by_cases heq:v=z
  ·subst v
   rw[Equiv.swap_apply_right] at hh
   exact hz ⟨U,hu,hh,hzu⟩
  rw[Equiv.swap_apply_of_ne_of_ne hne heq] at hh
  exact h₁ v e hf hx hv hh hzu
 have hz':z∉e:=by
  intro hz'
  have hxu:=hm z hz'
  rw[Equiv.swap_apply_right] at hxu
  obtain ⟨v,hv,hne,_⟩:=L83_m156 hc hz'
  have hh:=hm v hv
  rw[Equiv.swap_apply_of_ne_of_ne (show v≠x from fun h=> hx (h ▸ hv)) hne] at hh
  exact h₂ v hh e hf hv hz' hxu
 refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,hf⟩
 intro v hv
 have hh:=hm v hv
 rwa [Equiv.swap_apply_of_ne_of_ne (show v≠x from fun h=> hx (h ▸ hv))
  (show v≠z from fun h=> hz' (h ▸ hv))] at hh
theorem L83_m158 {Q:Fam n} (hc:capOK H Q) (x z:Fin n):
  let C:=fun a:Fin n=> univ.filter fun v=>∃ U∈Q,a∈U∧v∈U
  let D:=L83_m154 H
  z∉C x∪(D x).biUnion C∪(C x).biUnion D →
  capOK H (L83_m145 Q x z):=by
 intro C D hz V hv
 obtain ⟨U,hu,rfl⟩:=mem_map.mp hv
 simp only[mem_union,not_or] at hz
 refine (card_le_card (L83_m157 (H:=H) hu x z ?_ ?_ ?_)).trans (hc U hu)
 ·exact fun h=> hz.1.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
 ·intro v e he hx hv hu' hz'
  exact hz.1.2 (mem_biUnion.mpr ⟨v,mem_biUnion.mpr
   ⟨e,mem_filter.mpr ⟨he,hx⟩,hv⟩,mem_filter.mpr
   ⟨mem_univ _,U,hu,hu',hz'⟩⟩)
 ·intro v hv e he hv' hz' hx
  exact hz.2 (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,U,hu,hx,hv⟩,
   mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hv'⟩,hz'⟩⟩)
theorem L83_m159 {T:Block n} {Q:Fam n} {c:ℕ} (hq:Q∈shapes T K c r)
  (hc:capOK H Q) {x:Fin n} (hx:x∈T):
  ((inside H∩inside Q).filter fun e=> x∈e).card≤4:=by
 obtain ⟨hd,he,_⟩:=L83_m24 hq
 rw[←he] at hx
 obtain ⟨U,hu,hx⟩:=mem_biUnion.mp hx
 refine (card_le_card ?_).trans (hc U hu)
 intro e he
 obtain ⟨he,hxe⟩:=mem_filter.mp he
 obtain ⟨hf,hq⟩:=mem_inter.mp he
 obtain ⟨V,hv,hv'⟩:=mem_biUnion.mp hq
 rw[L83_m39 hd hu hv hx ((mem_powersetCard.mp hv').1 hxe)]
 exact mem_inter.mpr ⟨hv',hf⟩
theorem L83_m160 {Q:Fam n} {e:Block n} {x z:Fin n}
  (he:e∈inside Q) (hx:x∉e) (hz:z∉e):
  e∈inside (L83_m145 Q x z):=by
 obtain ⟨U,hu,hv⟩:=mem_biUnion.mp he
 obtain ⟨hs,hc⟩:=mem_powersetCard.mp hv
 refine mem_biUnion.mpr ⟨_,(mem_map' _).mpr hu,
  mem_powersetCard.mpr ⟨?_,hc⟩⟩
 intro v hv
 change v∈U.map (Equiv.swap x z).toEmbedding
 rw[mem_map_equiv]
 change Equiv.swap x z v∈U
 rw[Equiv.swap_apply_of_ne_of_ne (show v≠x from fun h=> hx (h ▸ hv))
  (show v≠z from fun h=> hz (h ▸ hv))]
 exact hs hv
include hn h in
theorem L83_m161
  {T:Block n} {Q:Fam n} (hq:Q∈shapes T K (b-1) r) {x z:Fin n}
  (hx:x∈T) (hz:z∈T)
  (hcap:capOK H Q→ capOK H (L83_m145 Q x z)):
  partWeight b H Q≤2^8*exp (2*((b-1:ℕ):ℝ)*powN n (-489/1000)) *
   partWeight b H (L83_m145 Q x z):=by
 by_cases hc:capOK H Q
 ·let P:=L83_m145 Q x z
  obtain ⟨hd,_,_,hs,_⟩:=L83_m24 (L83_m105 hq _ (L83_m152 hx hz))
  refine L83_m143 hn h H Q P (L83_m146 hd (fun U hu=>(hs U hu).2.2) x z rfl)
   (hcap hc) 8 ?_
  let A:=inside H∩inside Q
  have ht:A⊆(inside H∩inside P) ∪
    ((A.filter fun e=> x∈e)∪(A.filter fun e=> z∈e)):=by
   intro e he
   by_cases he':x∈e
   ·exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he,he'⟩))
   by_cases he'':z∈e
   ·exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he,he''⟩))
   obtain ⟨he₁,he₂⟩:=mem_inter.mp he
   exact mem_union_left _ (mem_inter.mpr ⟨he₁,L83_m160 he₂ he' he''⟩)
  have ht':A.card≤(inside H∩inside P).card+8:=
   (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add
     (L83_m159 hq hc hx) (L83_m159 hq hc hz))) _))
  unfold Ipair
  exact_mod_cast ht'
 ·rw[partWeight,if_neg hc]
  exact mul_nonneg (by positivity) (L83_m2 _ _ _)
theorem L83_m162 {T:Block n} {x:Fin n} (hx:x∈T) {c:ℕ}
  (S:Block n) (hs:S⊆T) (F G:Fam n→ℝ)
  (φ:Fam n→Fin n→ℝ) (good:Fam n→Block n) {p:ℝ}
  (hp:0≤ p) (hg:∀ Q∈shapes T K c r,0≤G Q)
  (hφ:∀ Q∈shapes T K c r,∀ z∈S,0≤φ Q z)
  (hsub:∀ Q∈shapes T K c r,good Q⊆S)
  (hprice:∀ Q∈shapes T K c r,∀ z∈good Q,
   let Q':=L83_m145 Q x z
   F Q≤ p*(G Q'*φ Q' z)):
  (∑ Q∈shapes T K c r,((good Q).card:ℝ)*F Q) ≤
   p*∑ Q∈shapes T K c r,G Q*∑ z∈S,φ Q z:=by
 let A:=shapes T K c r
 let f:=fun Q:Fam n=> fun z:Fin n=>L83_m145 Q x z
 calc
  _≤∑ Q∈A,∑ z∈S,p*(G (f Q z)*φ (f Q z) z):=by
   apply sum_le_sum
   intro Q hq
   rw[←nsmul_eq_mul,←sum_const]
   refine (sum_le_sum (s:=good Q) (fun z hz=> hprice Q hq z hz)).trans ?_
   apply sum_le_sum_of_subset_of_nonneg (hsub Q hq)
   intro z hz _
   have hq':=L83_m105 hq _ (L83_m152 hx (hs hz))
   exact mul_nonneg hp (mul_nonneg (hg _ hq') (hφ _ hq' z hz))
  _=∑ Q∈A,∑ z∈S,p*(G Q*φ Q z):=by
   rw[sum_comm,sum_comm (s:=A)]
   apply sum_congr rfl
   intro z hz
   exact L83_m153 hx (hs hz) K c r (fun Q=> p*(G Q*φ Q z))
  _=_:=by simp only[A,mul_sum]
include hn h u in
theorem L83_m163:
  let Δ:=powN n (5101/10000)
  let p:=2*((b-1:ℕ):ℝ)*powN n (-489/1000)
  100≤(M:ℝ)∧100000*((b-1:ℕ):ℝ)*(1+Δ)≤M∧2^8*exp p≤768:=by
 intro Δ p
 obtain ⟨h1,h2⟩:=L83_m116 hn h u Δ le_rfl
 have h3:powN n (-478/1000)≤1:=
  (L83_m15 hn (show (-478:ℝ)/1000≤0 by norm_num)).trans (rpow_zero _).le
 have h4:=L83_m68 u
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hm:100≤(M:ℝ):=by linarith only[hl,h4,log_le_sub_one_of_pos hp]
 refine ⟨hm,?_,?_⟩
 ·simpa using (div_le_iff₀ (L83_m69 hn u)).mp (h1.trans h3)
 ·have he:exp p≤ exp 1:=exp_le_exp.mpr (h2.trans h3)
  linarith only[exp_one_lt_d9,he]
include hn h u in
theorem L83_m164 {T:Block n} (ht:T.card=M)
  (B:Block n) (hb:(B.card:ℝ)≤M/2+1)
  (f:Fam n→ℝ) (hf:∀ Q∈shapes T K (b-1) r,0≤ f Q)
  (hi:∀ Q∈shapes T K (b-1) r,∀ v∈T \ B,∀ z∈T \ B,
   f (L83_m145 Q v z)=f Q)
  (x v:Fin n) (hne:x≠v) (hv:v∈T \ B):
  let A:=shapes T K (b-1) r
  let C:=fun (Q:Fam n) (a:Fin n)=>
   univ.filter fun w=>∃ U∈Q,a∈U∧w∈U
  let W:=fun Q=> partWeight b H Q*f Q
  (M:ℝ)*(∑ Q∈A,if v∈C Q x then W Q else 0) ≤
   3000*((b-1:ℕ):ℝ)*∑ Q∈A,W Q:=by
 intro A C W
 let S:=T \ insert x B
 let D:=L83_m154 H
 let bad:=fun Q=>C Q v∪(D v).biUnion (C Q)∪(C Q v).biUnion D
 let F:=fun Q=> if v∈C Q x then W Q else 0
 let φ:=fun Q z=> if z∈C Q x then (1:ℝ) else 0
 let c:ℝ:=((b-1:ℕ):ℝ)
 let p:=2*((b-1:ℕ):ℝ)*powN n (-489/1000)
 have hw (Q) (hq:Q∈A):0≤W Q:=mul_nonneg (L83_m2 _ _ _) (hf Q hq)
 have hh (Q) (hq:Q∈A):0≤F Q:=by unfold F; split <;> simp [hw Q hq]
 have hs:S⊆T:=sdiff_subset
 obtain ⟨hm,hk,hp⟩:=L83_m163 hn h u
 have hcard (Q) (hq:Q∈A):(M:ℝ)/3≤((S \ bad Q).card:ℝ):=by
  have h1:T.card≤S.card+(B.card+1):=
   (card_le_card (show T⊆S∪insert x B by
    intro a ha
    by_cases hi:a∈insert x B
    ·exact mem_union_right _ hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hi⟩))).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
  rw[ht] at h1
  have h2:S.card≤(S \ bad Q).card+(bad Q).card:=by
   have he:=card_sdiff_add_card_inter S (bad Q)
   have hh:=card_le_card (show S∩bad Q⊆bad Q from inter_subset_right)
   omega
  have h3:(M:ℝ)≤S.card+((B.card:ℝ)+1):=by exact_mod_cast h1
  have h4:(S.card:ℝ)≤(S \ bad Q).card+(bad Q).card:=by exact_mod_cast h2
  have h5:((bad Q).card:ℝ)≤5*c*(1+powN n (5101/10000)):=L83_m155 hn h u hq v
  unfold c at h5
  linarith only[h3,h4,h5,hb,hm,hk]
 have hprice (Q) (hq:Q∈A) (z) (hz:z∈S \ bad Q):
   let Q':=L83_m145 Q v z
   F Q≤768*(W Q'*φ Q' z):=by
  intro Q'
  obtain ⟨hz,hbad⟩:=mem_sdiff.mp hz
  have hv':=(mem_sdiff.mp hv).1
  have ht':=hs hz
  have hq':Q'∈A:=L83_m105 hq _ (L83_m152 hv' ht')
  obtain ⟨hzT,hzB⟩:=mem_sdiff.mp hz
  simp only[mem_insert,not_or] at hzB
  unfold F
  split
  next hm=>
   obtain ⟨U,hu,hx,huv⟩:=(mem_filter.mp hm).2
   have hz':z∈C Q' x:=by
    refine mem_filter.mpr ⟨mem_univ _,_,(mem_map' _).mpr hu,?_,?_⟩
    ·change x∈U.map (Equiv.swap v z).toEmbedding
     rw[mem_map_equiv]
     simpa [Equiv.swap_apply_of_ne_of_ne hne (Ne.symm hzB.1)] using hx
    ·change z∈U.map (Equiv.swap v z).toEmbedding
     simpa [mem_map_equiv] using huv
   rw[show φ Q' z=1 from if_pos hz',mul_one]
   have hsw:f Q'=f Q:=hi Q hq v hv z (mem_sdiff.mpr ⟨hzT,hzB.2⟩)
   unfold W
   rw[hsw,←mul_assoc]
   refine mul_le_mul_of_nonneg_right ((L83_m161 hn h hq hv' ht'
    (fun hc=>L83_m158 hc v z hbad)).trans ?_) (hf Q hq)
   exact mul_le_mul_of_nonneg_right hp (L83_m2 _ _ _)
  next=>
   have hφ:0≤φ Q' z:=by unfold φ; split <;> norm_num
   exact mul_nonneg (by norm_num) (mul_nonneg (hw Q' hq') hφ)
 have hav:=L83_m162 (mem_sdiff.mp hv).1 S hs F W φ (fun Q=>S \ bad Q)
  (by norm_num:(0:ℝ)≤768) hw (fun Q _ z _=> by unfold φ; split <;> norm_num)
  (fun Q _=> sdiff_subset) hprice
 have hsφ (Q) (hq:Q∈A):(∑ z∈S,φ Q z)≤ c:=by
  unfold φ
  rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hsub:S.filter (fun z=> z∈C Q x)⊆C Q x:=
   fun z hz=>(mem_filter.mp hz).2
  exact cast_le.mpr ((card_le_card hsub).trans (L83_m149 hq x).1)
 have he:(M:ℝ)/3*(∑ Q∈A,F Q)≤768*((∑ Q∈A,W Q)*c):=by
  rw[mul_sum,sum_mul]
  refine (sum_le_sum (fun Q hq=> mul_le_mul_of_nonneg_right
   (hcard Q hq) (hh Q hq))).trans (hav.trans ?_)
  exact mul_le_mul_of_nonneg_left (sum_le_sum
   (fun Q hq=> mul_le_mul_of_nonneg_left (hsφ Q hq) (hw Q hq))) (by norm_num)
 have hp':=mul_nonneg (sum_nonneg hw) (show 0≤ c from cast_nonneg _)
 change (M:ℝ)*(∑ Q∈A,F Q)≤3000*c*(∑ Q∈A,W Q)
 linarith only[he,hp']
theorem L83_m165 {α β:Type} (A:Finset α) (D:Finset β)
  (w:α→ℝ) (p:α→β→Prop) [∀ a v,Decidable (p a v)] (h:∀ a∈A,0≤ w a)
  (t:ℝ) (ht:∀ v∈D,(∑ a∈A,if p a v then w a else 0)≤ t):
  (∑ a∈A,@ite ℝ (∃ v∈D,p a v) (Classical.propDecidable _) (w a) 0)≤D.card*t:=by
 calc
  _≤∑ a∈A,∑ v∈D,if p a v then w a else 0:=by
   apply sum_le_sum
   intro a ha
   have h₁ (v) (_:v∈D):0≤ if p a v then w a else 0:=by
    split <;> simp [h a ha]
   split
   next he=>
    obtain ⟨v,hv,hp⟩:=he
    simpa only [if_pos hp] using single_le_sum h₁ hv
   next=> exact sum_nonneg h₁
  _≤_:=by
   rw[sum_comm]
   simpa only [sum_const,nsmul_eq_mul] using sum_le_sum ht
include hn h u in
theorem L83_m166 {T:Block n} (ht:T.card=M)
  (B:Block n) (hb:(B.card:ℝ)≤M/2+1)
  (f:Fam n→ℝ) (hf:∀ Q∈shapes T K (b-1) r,0≤ f Q)
  (hi:∀ Q∈shapes T K (b-1) r,∀ v∈T \ B,∀ z∈T \ B,
   f (L83_m145 Q v z)=f Q)
  (x:Fin n) (D:Block n) (hd:(D.card:ℝ)≤2*powN n (5101/10000))
  (hfree:∀ v∈D,v≠x∧(v∈T \ B∨x∈T \ B)):
  let A:=shapes T K (b-1) r
  let C:=fun Q:Fam n=> univ.filter fun w=>∃ U∈Q,x∈U∧w∈U
  let W:=fun Q=> partWeight b H Q*f Q
  (∑ Q∈A,@ite ℝ (∃ v∈D,v∈C Q) (Classical.propDecidable _) (W Q) 0) ≤
   6000*((b-1:ℕ):ℝ)*powN n (5101/10000)/M*∑ Q∈A,W Q:=by
 intro A C W
 have hm:(0:ℝ)<M:=by linarith only[(L83_m163 hn h u).1]
 have hw (Q) (hq:Q∈A):0≤W Q:=mul_nonneg (L83_m2 _ _ _) (hf Q hq)
 let c:ℝ:=((b-1:ℕ):ℝ)
 refine (L83_m165 A D W (fun Q v=> v∈C Q) hw
  (3000*c*(∑ Q∈A,W Q)/M) ?_).trans ?_
 ·intro v hv
  rw[le_div_iff₀ hm,mul_comm]
  obtain ⟨hne,hx|hx⟩:=hfree v hv
  ·exact L83_m164 hn h u ht B hb f hf hi x v hne.symm hx
  ·have he (Q:Fam n):v∈C Q ↔
     x∈univ.filter (fun w=>∃ U∈Q,v∈U∧w∈U):=by
    simp only[C,mem_filter,mem_univ,true_and]
    apply exists_congr
    intro U
    tauto
   simp_rw[he]
   exact L83_m164 hn h u ht B hb f hf hi v x hne hx
 ·have h₀:=sum_nonneg hw
  have hc:0≤ c:=cast_nonneg _
  refine (mul_le_mul_of_nonneg_right hd (by positivity:0≤3000*c*(∑ Q∈A,W Q)/M)).trans_eq ?_
  unfold c
  ring
theorem L83_m167 {α β:Type} [DecidableEq β] (A:Finset α)
  (S:Finset β) (w:α→ℝ) (bad:α→Finset β)
  (p:α→Prop) (q:α→β→Prop) [DecidablePred p] [∀ a z,Decidable (q a z)]
  (hw:∀ a∈A,0≤ w a) (t e:ℝ)
  (hb:∀ a∈A,((bad a).card:ℝ)≤ t)
  (hp:(∑ a∈A,@ite ℝ (p a) (Classical.propDecidable _) (w a) 0)≤ e*∑ a∈A,w a)
  (hq:∀ z∈S,(∑ a∈A,@ite ℝ (q a z) (Classical.propDecidable _) (w a) 0)≤ e*∑ a∈A,w a):
  let keep:=fun a=>S.filter fun z=> z∉bad a∧¬ p a∧¬ q a z
  ((S.card:ℝ)-t-2*S.card*e)*(∑ a∈A,w a)≤∑ a∈A,((keep a).card:ℝ)*w a:=by
 intro keep
 have h₁:((S.card:ℝ)-t)*(∑ a∈A,w a)≤(∑ a∈A,((keep a).card:ℝ)*w a) +
   S.card*(∑ a∈A,@ite ℝ (p a) (Classical.propDecidable _) (w a) 0) +
   ∑ a∈A,∑ z∈S,@ite ℝ (q a z) (Classical.propDecidable _) (w a) 0:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hh:0≤∑ z∈S,@ite ℝ (q a z) (Classical.propDecidable _) (w a) 0:=by
   apply sum_nonneg
   intro z _
   split <;> simp [hw a ha]
  by_cases hpa:p a
  ·rw[if_pos hpa]
   have ht:0≤ t:=(cast_nonneg _).trans (hb a ha)
   linarith only[hh,mul_nonneg ht (hw a ha),
    mul_nonneg (cast_nonneg (α:=ℝ) (keep a).card) (hw a ha)]
  have heq:(∑ z∈@filter _ (q a) (Classical.decPred _) S,w a) =
    ∑ z∈S,@ite ℝ (q a z) (Classical.propDecidable _) (w a) 0:=by rw[sum_filter]
  rw[if_neg hpa,mul_zero,add_zero,←heq,sum_const,nsmul_eq_mul,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw a ha)
  have hs:S⊆bad a∪(keep a∪@filter _ (q a) (Classical.decPred _) S):=by
   intro z hz
   simp only[mem_union,keep,mem_filter,hz,hpa]
   tauto
  have h₂:(S.card:ℝ)≤(bad a).card+((keep a).card+((@filter _ (q a) (Classical.decPred _) S).card:ℝ)):=by
   exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  linarith only[h₂,hb a ha]
 rw[sum_comm (s:=A) (t:=S)] at h₁
 have h₂:=sum_le_sum hq
 rw[sum_const,nsmul_eq_mul] at h₂
 linarith only[h₁,h₂,mul_le_mul_of_nonneg_left hp (cast_nonneg (α:=ℝ) S.card)]
theorem L83_m168 {c Δ M s:ℝ} (hm:100≤M) (hc:1≤ c) (hd:0≤Δ)
  (hs:M/2≤ s) (hs':s≤M):
  (1-100000*c*(1+Δ)/M)*s≤(s-1)-5*c*(1+Δ)-2*(s-1)*(6000*c*Δ/M):=by
 have hp:0<M:=by linarith
 have h1:=mul_le_mul_of_nonneg_right hs (show 0≤ c*(1+Δ) by positivity)
 have h2:=mul_le_mul_of_nonneg_right hs' (show 0≤ c*Δ by positivity)
 field_simp
 linarith only[h1,h2,hp,mul_le_mul_of_nonneg_right hc hp.le,
  mul_nonneg (show 0≤ c by linarith) hd,mul_nonneg (mul_nonneg
   (show 0≤ c by linarith) hd) hp.le]
include hn h u in
theorem L83_m169 {T:Block n} (ht:T.card=M)
  (B:Block n) (hb:(B.card:ℝ)≤M/2) {x:Fin n} (hx:x∈T \ B)
  (f:Fam n→ℝ) (hf:∀ Q∈shapes T K (b-1) r,0≤ f Q)
  (hi:∀ Q∈shapes T K (b-1) r,∀ v∈T \ insert x B,∀ z∈T \ insert x B,
   f (L83_m145 Q v z)=f Q):
  let A:=shapes T K (b-1) r
  let C:=fun (Q:Fam n) (a:Fin n)=>
   univ.filter fun w=>∃ U∈Q,a∈U∧w∈U
  let D:=L83_m154 H
  let W:=fun Q=> partWeight b H Q*f Q
  let S:=T \ insert x B
  let bad:=fun Q=>C Q x∪(D x).biUnion (C Q)∪(C Q x).biUnion D
  let keep:=fun Q=>S.filter fun z=>
   z∉bad Q∧¬ (∃ v∈D x∩S,v∈C Q x)∧¬ ∃ v∈(D z).erase z,v∈C Q z
  (1-100000*((b-1:ℕ):ℝ)*(1+powN n (5101/10000))/M)*((T \ B).card:ℝ) *
   (∑ Q∈A,W Q)≤∑ Q∈A,((keep Q).card:ℝ)*W Q:=by
 intro A C D W S bad keep
 let Δ:=powN n (5101/10000)
 let c:ℝ:=((b-1:ℕ):ℝ)
 have hd:0≤Δ:=rpow_nonneg (cast_nonneg _) _
 have hc:1≤ c:=by unfold c; exact_mod_cast (L83_m70 hn u).2.2
 have hw (Q) (hq:Q∈A):0≤W Q:=mul_nonneg (L83_m2 _ _ _) (hf Q hq)
 have hS:S=(T \ B).erase x:=by
  ext v
  simp only[S,Finset.mem_sdiff,mem_insert,mem_erase]
  tauto
 have hs:(S.card:ℝ)=(T \ B).card-(1:ℝ):=by
  rw[hS,card_erase_of_mem hx,cast_sub (card_pos.mpr ⟨_,hx⟩),cast_one]
 have hh:(M:ℝ)/2≤(T \ B).card:=by
  have h1:=card_sdiff_add_card_inter T B
  rw[ht] at h1
  have h2:=card_le_card (show T∩B⊆B from inter_subset_right)
  have h3:(M:ℝ)≤(T \ B).card+(B.card:ℝ):=by
   exact_mod_cast (show M≤(T \ B).card+B.card by omega)
  linarith
 have hh':((T \ B).card:ℝ)≤M:=
  cast_le.mpr ((card_le_card sdiff_subset).trans_eq ht)
 have hb':((insert x B).card:ℝ)≤M/2+1:=by
  rw[card_insert_of_notMem (mem_sdiff.mp hx).2,cast_add,cast_one]
  linarith
 let P:=fun Q=>∃ v∈D x∩S,v∈C Q x
 let R:=fun Q z=>∃ v∈(D z).erase z,v∈C Q z
 refine le_trans ?_ (L83_m167 A S W bad P R hw (5*c*(1+Δ)) (6000*c*Δ/M)
  (fun Q hq=>L83_m155 hn h u hq x) ?_ ?_)
 ·rw[hs]
  exact mul_le_mul_of_nonneg_right (L83_m168 (L83_m163 hn h u).1 hc hd hh hh')
   (sum_nonneg hw)
 ·refine L83_m166 hn h u ht _ hb' f hf hi x (D x∩S)
   ((cast_le.mpr (card_le_card inter_subset_left)).trans
    (L83_m151 hn h u x)) ?_
  intro v hv
  have hv':=(mem_inter.mp hv).2
  refine ⟨?_,Or.inl hv'⟩
  rw[hS] at hv'
  exact (mem_erase.mp hv').1
 ·intro z hz
  refine L83_m166 hn h u ht _ hb' f hf hi z ((D z).erase z)
   ((cast_le.mpr (card_le_card (erase_subset _ _))).trans
    (L83_m151 hn h u z)) ?_
  exact fun v hv=>⟨(mem_erase.mp hv).1,Or.inr hz⟩
theorem L83_m170 {T:Block n} {Q:Fam n} {c:ℕ} (hq:Q∈shapes T K c r)
  (B:Block n) (x z:Fin n):
  let C:=fun a:Fin n=> univ.filter fun w=>∃ U∈Q,a∈U∧w∈U
  let D:=L83_m154 H
  let S:=T \ insert x B
  let Q':=L83_m145 Q x z
  ¬ (∃ v∈D x∩S,v∈C x)→(¬ ∃ v∈(D z).erase z,v∈C z) →
  (inside H∩inside Q) \ pairs (insert x B)⊆(inside H∩inside Q') \ pairs B:=by
 intro C D S Q' h₁ h₂ e he
 obtain ⟨he,hnot⟩:=mem_sdiff.mp he
 obtain ⟨hf,he⟩:=mem_inter.mp he
 obtain ⟨U,hu,he'⟩:=mem_biUnion.mp he
 obtain ⟨hs,hc⟩:=mem_powersetCard.mp he'
 have hx:x∉e:=by
  intro hx
  obtain ⟨v,hv,hne,hall⟩:=L83_m156 hc hx
  have hv':v∉insert x B:=by
   intro hh
   refine hnot (mem_powersetCard.mpr ⟨?_,hc⟩)
   intro w hw
   rcases hall w hw with rfl|rfl
   ·exact mem_insert_self _ _
   ·exact hh
  have ht:=(L83_m24 hq).2.2.2.1 U hu
  exact h₁ ⟨v,mem_inter.mpr ⟨mem_biUnion.mpr
   ⟨e,mem_filter.mpr ⟨hf,hx⟩,hv⟩,mem_sdiff.mpr ⟨ht.1 (hs hv),hv'⟩⟩,
   mem_filter.mpr ⟨mem_univ _,U,hu,hs hx,hs hv⟩⟩
 have hz:z∉e:=by
  intro hz
  obtain ⟨v,hv,hne,_⟩:=L83_m156 hc hz
  exact h₂ ⟨v,mem_erase.mpr ⟨hne,mem_biUnion.mpr
   ⟨e,mem_filter.mpr ⟨hf,hz⟩,hv⟩⟩,
   mem_filter.mpr ⟨mem_univ _,U,hu,hs hz,hs hv⟩⟩
 refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hf,L83_m160 he hx hz⟩,?_⟩
 intro hh
 exact hnot (mem_powersetCard.mpr
  ⟨(mem_powersetCard.mp hh).1.trans (subset_insert _ _),hc⟩)
theorem L83_m171 (Q:Fam n) (x z:Fin n):
  L83_m145 (L83_m145 Q x z) x z=Q:=by
 ext U
 unfold L83_m145
 rw[mem_map_equiv,mem_map_equiv]
 have hU:(Equiv.swap x z).finsetCongr.symm
   ((Equiv.swap x z).finsetCongr.symm U)=U:=by
  ext v
  simp [mem_map_equiv]
 rw[hU]
theorem L83_m172 (H Q:Fam n) (A:Block n) {x z:Fin n}
  (hx:x∉A) (hz:z∉A):
  inside H∩inside (L83_m145 Q x z)∩pairs A =
   inside H∩inside Q∩pairs A:=by
 have hs (V:Fam n):inside H∩inside V∩pairs A ⊆
   inside H∩inside (L83_m145 V x z)∩pairs A:=by
  intro e he
  obtain ⟨hf,he⟩:=mem_inter.mp he
  obtain ⟨h₁,h₂⟩:=mem_inter.mp hf
  have he':=(mem_powersetCard.mp he).1
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨h₁,
   L83_m160 h₂ (fun h=> hx (he' h)) (fun h=> hz (he' h))⟩,he⟩
 exact Subset.antisymm (by simpa only [L83_m171] using hs (L83_m145 Q x z)) (hs Q)
include hn h in
theorem L83_m173
  {T:Block n} {P Q:Fam n} (hq:Q∈shapes T K (b-1) r)
  (A B:Block n) (he:∃ v z,Q=L83_m145 P v z)
  (hcap:capOK H P→ capOK H Q)
  (hl:(inside H∩inside P) \ pairs A⊆(inside H∩inside Q) \ pairs B):
  let w:=fun (S:Block n) (V:Fam n)=>
   exp (-((inside H∩inside V∩pairs S).card:ℝ)*log 2)
  partWeight b H P*w A P≤ exp (2*((b-1:ℕ):ℝ)*powN n (-489/1000)) *
   (partWeight b H Q*w B Q):=by
 intro w
 by_cases hp:capOK H P
 ·obtain ⟨v,z,he⟩:=he
  obtain ⟨hd,_,_,hs,_⟩:=L83_m24 hq
  have hc:=L83_m146 hd (fun U hu=>(hs U hu).2.2) v z he
  have h1:Ipair H P-((inside H∩inside P∩pairs A).card:ℝ) ≤
    Ipair H Q-((inside H∩inside Q∩pairs B).card:ℝ):=by
   rw[sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
   unfold Ipair
   have ht:=card_le_card hl
   have h2:=card_sdiff_add_card_inter (inside H∩inside P) (pairs A)
   have h3:=card_sdiff_add_card_inter (inside H∩inside Q) (pairs B)
   exact_mod_cast (show (inside H∩inside P).card+(inside H∩inside Q∩pairs B).card ≤
    (inside H∩inside Q).card+(inside H∩inside P∩pairs A).card by omega)
  unfold w
  rw[L83_m141 b H P hp,L83_m141 b H Q (hcap hp),←exp_add,←exp_add,
   ←exp_add,exp_le_exp]
  linarith only[L83_m142 hn h H P Q hc,
   mul_le_mul_of_nonneg_right h1 (L83_m11.le:0≤ log 2)]
 ·rw[partWeight,if_neg hp,zero_mul]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (L83_m2 _ _ _) (exp_pos _).le)
include hn h u in
theorem L83_m174 {T:Block n} (ht:T.card=M)
  (B:Block n) (hb:(B.card:ℝ)≤M/2) {x:Fin n} (hx:x∈T \ B)
  (f:Fam n→ℝ) (hf:∀ Q∈shapes T K (b-1) r,0≤ f Q)
  (hi:∀ Q∈shapes T K (b-1) r,∀ v∈T \ insert x B,∀ z∈T \ insert x B,
   f (L83_m145 Q v z)=f Q):
  let A:=shapes T K (b-1) r
  let W:=fun (S:Block n) (Q:Fam n)=> partWeight b H Q *
   exp (-((inside H∩inside Q∩pairs S).card:ℝ)*log 2)
  ((T \ B).card:ℝ)*(∑ Q∈A,W (insert x B) Q*f Q) ≤
   exp (powN n (-47/100))*∑ Q∈A,W B Q *
    ∑ z∈T \ B,f (L83_m145 Q x z):=by
 intro A W
 let ψ:=fun Q:Fam n=> exp (-((inside H∩inside Q∩pairs (insert x B)).card:ℝ)
*log 2)*f Q
 have hp (Q) (hq:Q∈A):0≤ψ Q:=mul_nonneg (exp_pos _).le (hf Q hq)
 have he (Q) (hq:Q∈A) (v) (hv:v∈T \ insert x B) (z) (hz:z∈T \ insert x B):
   ψ (L83_m145 Q v z)=ψ Q:=by
  unfold ψ
  rw[hi Q hq v hv z hz,L83_m172 H Q _ (mem_sdiff.mp hv).2 (mem_sdiff.mp hz).2]
 have hk:=L83_m169 hn h u ht B hb hx ψ hp he
 let F:=fun Q=> partWeight b H Q*ψ Q
 let φ:=fun (Q:Fam n) (z:Fin n)=> f (L83_m145 Q x z)
 let c:ℝ:=((b-1:ℕ):ℝ)
 let p:=2*c*powN n (-489/1000)
 let Δ:=powN n (5101/10000)
 have hw (Q) (_:Q∈A):0≤W B Q:=mul_nonneg (L83_m2 _ _ _) (exp_pos _).le
 have hφ (Q) (hq:Q∈A) (z) (hz:z∈T \ B):0≤φ Q z:=
  hf _ (L83_m105 hq _ (L83_m152 (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1))
 have hX:0≤∑ Q∈A,F Q:=sum_nonneg fun Q hq=>
  mul_nonneg (L83_m2 _ _ _) (hp Q hq)
 have hY:0≤∑ Q∈A,W B Q*∑ z∈T \ B,φ Q z:=
  sum_nonneg fun Q hq=> mul_nonneg (hw Q hq) (sum_nonneg (hφ Q hq))
 obtain ⟨hη,hp'⟩:=L83_m116 hn h u Δ le_rfl
 have hd:0≤Δ:=rpow_nonneg (cast_nonneg _) _
 have hw' (Q:Fam n):W (insert x B) Q*f Q=F Q:=mul_assoc _ _ _
 simp_rw[hw']
 suffices hh:((T \ B).card:ℝ)*(∑ Q∈A,F Q) ≤
   (2:ℝ)^0*exp (powN n (-47/100))*∑ Q∈A,W B Q*∑ z∈T \ B,φ Q z by
  simpa only [pow_zero,one_mul] using hh
 refine L83_m115 hn 0 hX hY (cast_nonneg _) (by positivity) hη hp' ?_
 rw[pow_zero,one_mul]
 refine hk.trans (L83_m162 (mem_sdiff.mp hx).1 (T \ B) sdiff_subset
  F (W B) φ _ (exp_pos p).le hw hφ ?_ ?_)
 ·intro Q _ z hz
  have ht:=mem_sdiff.mp (mem_filter.mp hz).1
  exact mem_sdiff.mpr ⟨ht.1,fun h=> ht.2 (mem_insert_of_mem h)⟩
 ·intro Q hq z hz Q'
  obtain ⟨hz,h₀,h₁,h₂⟩:=mem_filter.mp hz
  have hq':Q'∈A:=
   L83_m105 hq _ (L83_m152 (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1)
  have hcost:=L83_m173 hn h hq' (insert x B) B ⟨x,z,rfl⟩
   (fun hc=>L83_m158 hc x z h₀) (L83_m170 hq B x z h₁ h₂)
  have hφ':φ Q' z=f Q:=by unfold φ Q'; rw[L83_m171]
  rw[hφ',←mul_assoc,←hw']
  exact mul_le_mul_of_nonneg_right hcost (hf Q hq)
theorem L83_m175 {T:Block n} (K c:ℕ) (r:Profile) (B:Block n)
  {x:Fin n} (hx:x∈T \ B) (f:Fam n→ℝ):
  let A:=shapes T K c r
  ((T \ B).card:ℝ)*(∑ Q∈A,(1:ℝ)*f Q) ≤
   exp 0*∑ Q∈A,(1:ℝ) *
    ∑ z∈T \ B,f (L83_m145 Q x z):=by
 intro A
 simp only[exp_zero,one_mul]
 rw[sum_comm]
 have he (z) (hz:z∈T \ B):
   (∑ Q∈A,f (L83_m145 Q x z))=∑ Q∈A,f Q:=
  L83_m153 (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1 K c r f
 rw[sum_congr rfl he,sum_const,nsmul_eq_mul]
theorem L83_m176 {J U:Block n} {x z:Fin n} (hx:x∉J) (hz:z∉J):
  insert x J⊆U.map (Equiv.swap x z).toEmbedding↔z∈U∧J⊆U:=by
 have hh (v) (hv:v∈J):v∈U.map (Equiv.swap x z).toEmbedding↔v∈U:=by
  rw[mem_map_equiv]
  change Equiv.swap x z v∈U↔v∈U
  rw[Equiv.swap_apply_of_ne_of_ne (show v≠x from fun h=> hx (h ▸ hv))
   (show v≠z from fun h=> hz (h ▸ hv))]
 rw[insert_subset_iff,mem_map_equiv]
 change Equiv.swap x z x∈U∧_↔_
 rw[Equiv.swap_apply_left]
 exact and_congr_right fun _=>⟨fun h v hv=>(hh v hv).mp (h hv),
  fun h v hv=>(hh v hv).mpr (h hv)⟩
theorem L83_m177 {J U:Block n} {x z:Fin n} (hx:x∉J) (hz:z∉J):
  J⊆U.map (Equiv.swap x z).toEmbedding↔J⊆U:=by
 have hh (v) (hv:v∈J):v∈U.map (Equiv.swap x z).toEmbedding↔v∈U:=by
  rw[mem_map_equiv]
  change Equiv.swap x z v∈U↔v∈U
  rw[Equiv.swap_apply_of_ne_of_ne (show v≠x from fun h=> hx (h ▸ hv))
   (show v≠z from fun h=> hz (h ▸ hv))]
 exact ⟨fun h v hv=>(hh v hv).mp (h hv),fun h v hv=>(hh v hv).mpr (h hv)⟩
theorem L83_m178 (Q:Fam n) (J:Block n)
  (l:Block n→ℝ) (hl:∀ U,0≤ l U):
  0≤∑ U∈Q,if J⊆U then l U else 0:=by
 apply sum_nonneg
 intro U _
 split
 ·exact hl _
 ·exact le_rfl
theorem L83_m179 {T B J:Block n} (Q:Fam n) (l:Block n→ℝ)
  (hl:∀ U,0≤ l U) (hi:∀ U:Block n,∀ v∈T \ B,∀ z∈T \ B,
   l (U.map (Equiv.swap v z).toEmbedding)=l U)
  {x:Fin n} (hx:x∈T \ (B∪J)):
  (∑ z∈T \ (B∪J),∑ V∈L83_m145 Q x z,
   if insert x J⊆V then l V else 0) ≤
  ∑ U∈Q,if J⊆U then l U*((U.card-J.card:ℕ):ℝ) else 0:=by
 let S:=T \ (B∪J)
 have hs (v) (hv:v∈S):v∈T \ B∧v∉J:=by
  simp only[S,Finset.mem_sdiff,mem_union] at hv ⊢
  tauto
 simp only[L83_m145,sum_map,Equiv.toEmbedding_apply,Equiv.finsetCongr_apply]
 rw[sum_comm]
 apply sum_le_sum
 intro U _
 have he (z) (hz:z∈S):
   (if insert x J⊆U.map (Equiv.swap x z).toEmbedding then
    l (U.map (Equiv.swap x z).toEmbedding) else 0) =
   if z∈U∧J⊆U then l U else 0:=by
  simp only[hi U x (hs x hx).1 z (hs z hz).1,L83_m176 (hs x hx).2 (hs z hz).2]
 refine le_trans (le_of_eq (sum_congr rfl he)) ?_
 by_cases hu:J⊆U
 ·simp only[hu,and_true,if_true]
  rw[←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hl U)
  have hsub:S.filter (fun z=> z∈U)⊆U \ J:=by
   intro z hz
   obtain ⟨hz,hzu⟩:=mem_filter.mp hz
   exact mem_sdiff.mpr ⟨hzu,(hs z hz).2⟩
  exact cast_le.mpr ((card_le_card hsub).trans_eq
   (card_sdiff_of_subset hu))
 ·simp [hu]
theorem L83_m180 {T B:Block n} {A:Finset (Fam n)}
  (W:Block n→Fam n→ℝ) (e:ℝ) (t:ℝ)
  (hw:∀ S,∀ Q∈A,0≤W S Q)
  (hs:∀ S:Block n,(S.card:ℝ)≤ t→∀ x∈T \ S,∀ f:Fam n→ℝ,
   (∀ Q∈A,0≤ f Q) →
   (∀ Q∈A,∀ v∈T \ insert x S,∀ z∈T \ insert x S,
    f (L83_m145 Q v z)=f Q) →
   ((T \ S).card:ℝ)*(∑ Q∈A,W (insert x S) Q*f Q) ≤
    exp e*∑ Q∈A,W S Q *
     ∑ z∈T \ S,f (L83_m145 Q x z))
  (g:Fam n→ℝ) (hg:∀ Q∈A,0≤ g Q)
  (hgi:∀ Q∈A,∀ v∈T \ B,∀ z∈T \ B,
   g (L83_m145 Q v z)=g Q)
  (J:Block n) (hj:J⊆T \ B) (ht:((B∪J).card:ℝ)≤ t)
  (l:Block n→ℝ) (hl:∀ U,0≤ l U)
  (hi:∀ U:Block n,∀ v∈T \ B,∀ z∈T \ B,
   l (U.map (Equiv.swap v z).toEmbedding)=l U):
  (((T \ B).card.descFactorial J.card):ℝ) *
   (∑ Q∈A,W (B∪J) Q*(g Q*∑ U∈Q,if J⊆U then l U else 0)) ≤
   exp (J.card*e)*∑ Q∈A,W B Q *
    (g Q*∑ U∈Q,l U*(U.card.descFactorial J.card:ℝ)):=by
 induction J using Finset.induction_on generalizing l with
 | empty=> simp
 | @insert x J hx ih=>
  have hh:=insert_subset_iff.mp hj
  let S:=B∪J
  have hx':x∈T \ S:=by
   simp only[S,Finset.mem_sdiff,mem_union] at hh ⊢
   tauto
  have he:B∪insert x J=insert x S:=by ext; simp [S]
  rw[he] at ht ⊢
  have ht':(S.card:ℝ)≤ t:=
   (cast_le.mpr (card_le_card (subset_insert x S))).trans ht
  let f:=fun Q:Fam n=> g Q*∑ U∈Q,if insert x J⊆U then l U else 0
  have hf (Q) (hq:Q∈A):0≤ f Q:=mul_nonneg (hg Q hq) (L83_m178 Q _ l hl)
  have hs' (v) (hv:v∈T \ S):v∈T \ B:=by
   simp only[S,Finset.mem_sdiff,mem_union] at hv ⊢
   tauto
  have hsub (v) (hv:v∈T \ insert x S):v∈T \ B∧v∉insert x J:=by
   simp only[S,Finset.mem_sdiff,mem_insert,mem_union] at hv ⊢
   tauto
  have hfi (Q) (hq:Q∈A) (v) (hv:v∈T \ insert x S) (z) (hz:z∈T \ insert x S):
    f (L83_m145 Q v z)=f Q:=by
   unfold f
   rw[hgi Q hq v (hsub v hv).1 z (hsub z hz).1,L83_m145,sum_map]
   simp only[Equiv.toEmbedding_apply,Equiv.finsetCongr_apply,
    L83_m177 (hsub v hv).2 (hsub z hz).2,hi _ v (hsub v hv).1 z (hsub z hz).1]
  let l':=fun U:Block n=> l U*((U.card-J.card:ℕ):ℝ)
  have hl' (U):0≤ l' U:=mul_nonneg (hl U) (cast_nonneg _)
  have hi' (U:Block n) (v) (hv:v∈T \ B) (z) (hz:z∈T \ B):
    l' (U.map (Equiv.swap v z).toEmbedding)=l' U:=by
   unfold l'
   rw[hi U v hv z hz,card_map]
  have h1:=hs S ht' x hx' f hf hfi
  let F:=fun Q:Fam n=> g Q*∑ U∈Q,if J⊆U then l' U else 0
  have h2:((T \ S).card:ℝ)*(∑ Q∈A,W (insert x S) Q*f Q) ≤
    exp e*∑ Q∈A,W S Q*F Q:=by
   refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (exp_pos _).le)
   intro Q hq
   apply mul_le_mul_of_nonneg_left _ (hw S Q hq)
   refine le_trans (le_of_eq (sum_congr rfl (fun z hz=>
    congrArg (fun a=> a*∑ V∈L83_m145 Q x z,
     if insert x J⊆V then l V else 0)
     (hgi Q hq x hh.1 z (hs' z hz))))) ?_
   rw[←mul_sum]
   exact mul_le_mul_of_nonneg_left (L83_m179 Q l hl hi hx') (hg Q hq)
  have he':(T \ S).card=(T \ B).card-J.card:=by
   rw[show T \ S=(T \ B) \ J by ext; simp [S]; tauto,card_sdiff_of_subset hh.2]
  have h3:=ih hh.2 ht' l' hl' hi'
  rw[card_insert_of_notMem hx,descFactorial_succ,cast_mul,←he']
  calc
   _=((T \ B).card.descFactorial J.card:ℝ) *
     (((T \ S).card:ℝ)*∑ Q∈A,W (insert x S) Q*f Q):=by unfold f; ac_rfl
   _≤((T \ B).card.descFactorial J.card:ℝ)*(exp e*∑ Q∈A,W S Q*F Q):=
    mul_le_mul_of_nonneg_left h2 (cast_nonneg _)
   _=exp e*(((T \ B).card.descFactorial J.card:ℝ)*∑ Q∈A,W S Q*F Q):=by ac_rfl
   _≤_:=by
    refine (mul_le_mul_of_nonneg_left h3 (exp_pos e).le).trans_eq ?_
    rw[←mul_assoc,←exp_add,cast_succ,add_mul,one_mul,add_comm e]
    congr 1
    apply sum_congr rfl
    intro Q _
    congr 2
    apply sum_congr rfl
    intro U _
    rw[descFactorial_succ,cast_mul]
    unfold l'
    ac_rfl
theorem L83_m181 {Q:Fam n} (hd:disj Q) (H:Fam n) {U B J:Block n}
  (hu:U∈Q) (hj:J⊆U):
  let R:=fun S=> inside H∩inside Q∩pairs S
  R (B∪J) \ R B⊆pairs U∩inside H ∧
   (Disjoint U B→Disjoint (pairs J) (inside H)→R (B∪J)⊆R B):=by
 intro R
 have hh (e) (he:e∈R (B∪J) \ R B):e∈pairs U∩inside H:=by
  obtain ⟨he,he'⟩:=mem_sdiff.mp he
  obtain ⟨hf,he⟩:=mem_inter.mp he
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp he
  obtain ⟨hf',hg⟩:=mem_inter.mp hf
  obtain ⟨V,hv,heV⟩:=mem_biUnion.mp hg
  have hns:¬ e⊆B:=fun h=> he' (mem_inter.mpr
   ⟨hf,mem_powersetCard.mpr ⟨h,hc⟩⟩)
  obtain ⟨x,hx⟩:=sdiff_nonempty.mpr hns
  obtain ⟨hx,hxb⟩:=mem_sdiff.mp hx
  have hxJ:=(mem_union.mp (hs hx)).resolve_left hxb
  rw[L83_m39 hd hu hv (hj hxJ) ((mem_powersetCard.mp heV).1 hx)]
  exact mem_inter.mpr ⟨heV,hf'⟩
 refine ⟨fun _ he=> hh _ he,?_⟩
 intro hb hd' e he
 by_contra hn
 obtain ⟨hu',hf⟩:=mem_inter.mp (hh e (mem_sdiff.mpr ⟨he,hn⟩))
 obtain ⟨hs,hc⟩:=mem_powersetCard.mp (mem_inter.mp he).2
 refine disjoint_left.mp hd' ?_ hf
 apply mem_powersetCard.mpr
 exact ⟨fun v hv=>(mem_union.mp (hs hv)).resolve_left
  (disjoint_left.mp hb ((mem_powersetCard.mp hu').1 hv)),hc⟩
theorem L83_m182 {Q:Fam n} (hd:disj Q) (hc:capOK H Q)
  {U B J:Block n} (hu:U∈Q) (hj:J⊆U) (l:ℝ)
  (hl:1≤ l) (hp:16≤ l∨(Disjoint U B∧Disjoint (pairs J) (inside H))∨inside H=∅):
  let R:=fun S=> inside H∩inside Q∩pairs S
  1≤ exp (-((R (B∪J)).card:ℝ)*log 2) *
   (exp (((R B).card:ℝ)*log 2)*l):=by
 intro R
 obtain ⟨hs,hs'⟩:=L83_m181 (B:=B) hd H hu hj
 rw[←mul_assoc,←exp_add]
 have hd':0≤ log 2:=L83_m11.le
 rcases hp with hp|hp
 ·have ht:(R (B∪J)).card≤(R B).card+4:=by
   have h1:(R (B∪J) \ R B).card≤4:=(card_le_card hs).trans (hc U hu)
   have h2:=card_sdiff_add_card_inter (R (B∪J)) (R B)
   have h3:=card_le_card (show R (B∪J)∩R B⊆R B from inter_subset_right)
   omega
  have ht':((R (B∪J)).card:ℝ)≤(R B).card+4:=by exact_mod_cast ht
  have he:(1:ℝ)=exp (-4*log 2)*16:=by
   rw[neg_mul,exp_neg,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,exp_nat_mul,
    exp_log (by positivity)]
   norm_num
  rw[he]
  exact mul_le_mul (exp_le_exp.mpr
   (by linarith only[mul_le_mul_of_nonneg_right ht' hd'])) hp (by norm_num) (exp_pos _).le
 ·have ht:((R (B∪J)).card:ℝ)≤(R B).card:=by
   rcases hp with ⟨h1,h2⟩|hh
   ·exact cast_le.mpr (card_le_card (hs' h1 h2))
   ·simp [R,hh]
  exact one_le_mul_of_one_le_of_one_le (one_le_exp
   (by linarith only[mul_le_mul_of_nonneg_right ht hd'])) hl
theorem L83_m183 (Y Q:Fam n) {v z:Fin n} (hv:v∉unionV Y) (hz:z∉unionV Y):
  (∀ J∈Y,∃ U∈L83_m145 Q v z,J⊆U) ↔
  (∀ J∈Y,∃ U∈Q,J⊆U):=by
 have hh (J) (hj:J∈Y):J⊆unionV Y:=fun _ ha=> mem_biUnion.mpr ⟨J,hj,ha⟩
 constructor
 ·intro h J hj
  obtain ⟨U,hu,hju⟩:=h J hj
  obtain ⟨V,hv',rfl⟩:=mem_map.mp hu
  exact ⟨V,hv',(L83_m177 (fun h=> hv (hh J hj h)) (fun h=> hz (hh J hj h))).mp hju⟩
 ·intro h J hj
  obtain ⟨U,hu,hju⟩:=h J hj
  exact ⟨_,(mem_map' _).mpr hu,
   (L83_m177 (fun h=> hv (hh J hj h)) (fun h=> hz (hh J hj h))).mpr hju⟩
theorem L83_m184 {T:Block n} {A:Finset (Fam n)} (H:Fam n)
  (w:Fam n→ℝ) (e t:ℝ) (hw:∀ Q∈A,0≤ w Q)
  (hd:∀ Q∈A,disj Q) (hc:∀ Q∈A,w Q≠0→ capOK H Q)
  (hs:let W:=fun (S:Block n) (Q:Fam n)=> w Q *
     exp (-((inside H∩inside Q∩pairs S).card:ℝ)*log 2)
   ∀ S:Block n,(S.card:ℝ)≤ t→∀ x∈T \ S,∀ f:Fam n→ℝ,
   (∀ Q∈A,0≤ f Q) →
   (∀ Q∈A,∀ v∈T \ insert x S,∀ z∈T \ insert x S,
    f (L83_m145 Q v z)=f Q) →
   ((T \ S).card:ℝ)*(∑ Q∈A,W (insert x S) Q*f Q) ≤
    exp e*∑ Q∈A,W S Q *
     ∑ z∈T \ S,f (L83_m145 Q x z))
  (Y:Fam n) (J:Block n) (hj:J⊆T \ unionV Y) (ht:((unionV Y∪J).card:ℝ)≤ t)
  (l:Block n→ℝ) (hl:∀ U,1≤ l U)
  (hi:∀ U:Block n,∀ v∈T \ unionV Y,∀ z∈T \ unionV Y,
   l (U.map (Equiv.swap v z).toEmbedding)=l U)
  (hp:∀ U,16≤ l U∨(Disjoint U (unionV Y)∧Disjoint (pairs J) (inside H))∨inside H=∅)
  (C:ℝ) (hC:∀ Q∈A,(∑ U∈Q,l U*(U.card.descFactorial J.card:ℝ))≤C):
  let μ:=fun Z:Fam n=>∑ Q∈A,if ∀ I∈Z,∃ U∈Q,I⊆U then w Q else 0
  (((T \ unionV Y).card.descFactorial J.card):ℝ)*μ (insert J Y) ≤
   exp (J.card*e)*(C*μ Y):=by
 intro μ
 let B:=unionV Y
 let R:=fun (S:Block n) (Q:Fam n)=>((inside H∩inside Q∩pairs S).card:ℝ)*log 2
 let W:=fun S Q=> w Q*exp (-R S Q)
 let g:=fun Q:Fam n=> if ∀ I∈Y,∃ U∈Q,I⊆U then exp (R B Q) else 0
 have hW (S) (Q) (hq:Q∈A):0≤W S Q:=mul_nonneg (hw Q hq) (exp_pos _).le
 have hg (Q) (_:Q∈A):0≤ g Q:=by unfold g; split <;> positivity
 have hgi (Q) (_:Q∈A) (v) (hv:v∈T \ B) (z) (hz:z∈T \ B):
   g (L83_m145 Q v z)=g Q:=by
  have hv':=(mem_sdiff.mp hv).2
  have hz':=(mem_sdiff.mp hz).2
  unfold g R
  simp only[L83_m172 H Q B hv' hz',L83_m183 Y Q hv' hz']
 have hl' (U):0≤ l U:=zero_le_one.trans (hl U)
 have hs':
       ∀ S:Block n,(S.card:ℝ)≤ t→∀ x∈T \ S,∀ f:Fam n→ℝ,
       (∀ Q∈A,0≤ f Q) →
       (∀ Q∈A,∀ v∈T \ insert x S,∀ z∈T \ insert x S,
        f (L83_m145 Q v z)=f Q) →
       ((T \ S).card:ℝ)*(∑ Q∈A,W (insert x S) Q*f Q) ≤
       exp e*∑ Q∈A,W S Q *
        ∑ z∈T \ S,f (L83_m145 Q x z):=by
  simpa only [W,R,neg_mul] using hs
 refine le_trans ?_ ((L83_m180 W e t hW hs' g hg hgi J hj ht l hl' hi).trans ?_)
 ·apply mul_le_mul_of_nonneg_left _ (cast_nonneg _)
  unfold μ
  apply sum_le_sum
  intro Q hq
  have h0:=mul_nonneg (hW (B∪J) Q hq) (mul_nonneg (hg Q hq) (L83_m178 Q J l hl'))
  by_cases hp':∀ I∈insert J Y,∃ U∈Q,I⊆U
  ·rw[if_pos hp']
   by_cases hw':w Q=0
   ·rw[hw']; exact h0
   obtain ⟨U,hu,hju⟩:=hp' J (mem_insert_self _ _)
   have hh:∀ I∈Y,∃ U∈Q,I⊆U:=fun I hI=> hp' I (mem_insert_of_mem hI)
   have h1:=L83_m182 (B:=B) (hd Q hq) (hc Q hq hw') hu hju (l U) (hl U) (hp U)
   have h2:l U≤∑ V∈Q,if J⊆V then l V else 0:=by
    have hh' (V:Block n) (_:V∈Q):0≤ if J⊆V then l V else 0:=by
     split <;> simp [hl' V]
    simpa only [if_pos hju] using single_le_sum hh' hu
   refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (hg Q hq)) (hW _ Q hq))
   unfold W g R
   rw[if_pos hh,mul_assoc,←neg_mul]
   simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (hw Q hq)
  ·rw[if_neg hp']
   exact h0
 ·apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold μ
  rw[mul_sum]
  apply sum_le_sum
  intro Q hq
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
   (hC Q hq) (hg Q hq)) (hW B Q hq)).trans_eq ?_
  unfold W g
  split
  ·rw[exp_neg]
   field_simp
  ·simp only[zero_mul,mul_zero]
theorem L83_m185 (m a j:ℕ):
  m.descFactorial (a+j)=m.descFactorial a*(m-a).descFactorial j:=by
 induction j with
 | zero=> simp
 | succ j ih=>
  rw[Nat.add_succ,descFactorial_succ,descFactorial_succ (m-a),ih,
   Nat.sub_sub]
  exact mul_left_comm _ _ _
theorem L83_m186 (Y:Fam n) (J:Block n):
  unionV (insert J Y)=unionV Y∪J:=by
 ext v
 simp [unionV,or_comm]
theorem L83_m187 {T:Block n} (ht:T.card=M)
  (μ:Fam n→ℝ) (C:Block n→ℝ) (hc:∀ J,0≤C J) (e t:ℝ)
  (hstep:∀ Y:Fam n,∀ J:Block n,J⊆T \ unionV Y →
   ((unionV Y∪J).card:ℝ)≤ t →
   (((T \ unionV Y).card.descFactorial J.card):ℝ)*μ (insert J Y) ≤
    exp (J.card*e)*(C J*μ Y))
  {Y:Fam n} (hd:disj Y) (hs:unionV Y⊆T) (hb:((unionV Y).card:ℝ)≤ t):
  (M.descFactorial (unionV Y).card:ℝ)*μ Y ≤
   exp ((unionV Y).card*e)*(∏ J∈Y,C J)*μ ∅:=by
 induction Y using Finset.induction_on with
 | empty=> simp [unionV]
 | @insert J Y hj ih=>
  have hsub:Y⊆insert J Y:=subset_insert _ _
  have hd':disj Y:=fun _ hu _ hv=> hd (hsub hu) (hsub hv)
  have hh:Disjoint (unionV Y) J:=by
   refine disjoint_left.mpr ?_
   intro v hv hv'
   obtain ⟨U,hu,hvu⟩:=mem_biUnion.mp hv
   exact disjoint_left.mp (hd (hsub hu) (mem_insert_self J Y)
    (fun h=> hj (h ▸ hu))) hvu hv'
  rw[L83_m186] at hs hb ⊢
  have hY:unionV Y⊆T:=union_subset_iff.mp hs |>.1
  have hJ:J⊆T \ unionV Y:=fun v hv=> mem_sdiff.mpr
   ⟨(union_subset_iff.mp hs).2 hv,disjoint_left.mp hh.symm hv⟩
  have h1:=hstep Y J hJ hb
  rw[card_sdiff_of_subset hY,ht] at h1
  have h2:=ih hd' hY ((cast_le.mpr (card_le_card subset_union_left)).trans hb)
  rw[card_union_of_disjoint hh,L83_m185,cast_mul,prod_insert hj,
   cast_add,add_mul,exp_add]
  calc
   _=(M.descFactorial (unionV Y).card:ℝ) *
     (((M-(unionV Y).card).descFactorial J.card:ℝ)*μ (insert J Y)):=mul_assoc _ _ _
   _≤_:=by
    refine (mul_le_mul_of_nonneg_left h1 (cast_nonneg _)).trans ?_
    have h3:=mul_le_mul_of_nonneg_left h2 (mul_nonneg (exp_pos (J.card*e)).le (hc J))
    linarith only[h3]
theorem L83_m188 {a c:ℕ} (h:a≤ c) (j:ℕ):
  a.descFactorial j≤ c.descFactorial j:=by
 induction j with
 | zero=> simp
 | succ j ih=>
  rw[descFactorial_succ,descFactorial_succ]
  exact Nat.mul_le_mul (Nat.sub_le_sub_right h j) ih
theorem L83_m189 {T:Block n} {c:ℕ} {Q:Fam n} (hq:Q∈shapes T K c r)
  (j:ℕ):
  (∑ U∈Q,(U.card.descFactorial j:ℝ))≤K*(c.descFactorial j:ℝ):=by
 obtain ⟨_,_,hk,hs,_⟩:=L83_m24 hq
 have ht (U) (hu:U∈Q):(U.card.descFactorial j:ℝ)≤ c.descFactorial j:=
  cast_le.mpr (L83_m188 (hs U hu).2.2 j)
 simpa only [sum_const,nsmul_eq_mul,hk] using sum_le_sum ht
theorem L83_m190 {T:Block n} {c:ℕ} (ht:T.card=M)
  (K:ℕ) (r:Profile) {Y:Fam n} (hd:disj Y) (hs:unionV Y⊆T):
  let A:=shapes T K c r
  let μ:=fun Z:Fam n=>∑ Q∈A,if ∀ I∈Z,∃ U∈Q,I⊆U then (1:ℝ) else 0
  (M.descFactorial (unionV Y).card:ℝ)*μ Y ≤
   (∏ J∈Y,(K:ℝ)*c.descFactorial J.card)*A.card:=by
 intro A μ
 let C:=fun J:Block n=>(K:ℝ)*c.descFactorial J.card
 have hstep (Z:Fam n) (J:Block n) (hj:J⊆T \ unionV Z)
   (hb:((unionV Z∪J).card:ℝ)≤M):
   (((T \ unionV Z).card.descFactorial J.card):ℝ)*μ (insert J Z) ≤
    exp (J.card*0)*(C J*μ Z):=by
  refine L83_m184 (A:=A) ∅ (fun _=>1) 0 M (fun _ _=> zero_le_one)
   (fun _ hq=>(L83_m24 hq).1) ?_ ?_ Z J hj hb (fun _=>1)
   (fun _=> le_rfl) (fun _ _ _ _ _=> rfl) (fun _=>Or.inr (Or.inr (by simp [inside])))
   (C J) ?_
  ·intro Q _ _ U _
   simp [inside]
  ·intro W S _ x hx f _ _
   simpa [W,inside] using L83_m175 K c r S hx f
  ·intro Q hq
   simpa only [one_mul] using L83_m189 hq J.card
 have hbt:((unionV Y).card:ℝ)≤M:=cast_le.mpr ((card_le_card hs).trans_eq ht)
 have h1:=L83_m187 ht μ C (fun J=> by unfold C; positivity) 0 M hstep hd hs hbt
 have h0:μ ∅=A.card:=by simp [μ]
 simpa only [mul_zero,exp_zero,one_mul,h0,C] using h1
theorem L83_m191 {Q:Fam n} {T:Block n} {c:ℕ}
  (hq:Q∈shapes T K c r) (hc:1≤ c):
  (∑ U∈Q,(U.card.descFactorial 2:ℝ))=2*edgesIn c r ∧
  (∑ U∈Q,(U.card.descFactorial c:ℝ))=r c*(c.descFactorial c:ℝ):=by
 have he (i:ℕ):(i.descFactorial 2:ℝ)=2*d i:=by
  unfold d
  have hh:=descFactorial_eq_factorial_mul_choose i 2
  rw[hh,cast_mul]
  norm_num
 constructor
 ·rw[L83_m26 hq (fun i=>(i.descFactorial 2:ℝ)),edgesIn,mul_sum]
  apply sum_congr rfl
  intro i _
  rw[he]; ac_rfl
 ·rw[L83_m26 hq (fun i=>(i.descFactorial c:ℝ)),sum_eq_single_of_mem c
   (mem_Icc.mpr ⟨hc,le_rfl⟩)]
  intro i hi hne
  have hlt:i< c:=lt_of_le_of_ne (mem_Icc.mp hi).2 hne
  simp [descFactorial_eq_factorial_mul_choose,choose_eq_zero_of_lt hlt]
theorem L83_m192 {Q:Fam n} (hd:disj Q) (B:Block n):
  ((Q.filter fun U=>¬ Disjoint U B).card:ℝ)≤B.card:=by
 have hc:((Q.filter fun U=>¬ Disjoint U B).card:ℝ) ≤
   ∑ U∈Q,((U∩B).card:ℝ):=by
  rw[←sum_boole]
  apply sum_le_sum
  intro U _
  split
  next h=>
   obtain ⟨v,hv,hv'⟩:=not_disjoint_iff.mp h
   exact_mod_cast (show 1≤(U∩B).card from card_pos.mpr
    ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩)
  next=> exact cast_nonneg _
 have hs:(Q:Set (Block n)).PairwiseDisjoint (fun U=>U∩B):=
  fun _ hu _ hv hne=>(hd hu hv hne).mono inter_subset_left inter_subset_left
 have hsub:Q.biUnion (fun U=>U∩B)⊆B:=by
  intro v hv
  obtain ⟨U,_,hU⟩:=mem_biUnion.mp hv
  exact (mem_inter.mp hU).2
 rw[←cast_sum,←card_biUnion hs] at hc
 exact hc.trans (cast_le.mpr (card_le_card hsub))
theorem L83_m193 {Q:Fam n} {T:Block n} {c:ℕ}
  (hq:Q∈shapes T K c r) (B:Block n) (j:ℕ)
  (s L₀ a:ℝ) (hs:0≤ s) (hb:(B.card:ℝ)≤L₀)
  (ha:(∑ U∈Q,(U.card.descFactorial j:ℝ))≤ a):
  let l:=fun U:Block n=>1+16*s+(if ¬ Disjoint U B then (16:ℝ) else 0)
  (∑ U∈Q,l U*(U.card.descFactorial j:ℝ)) ≤
   (1+16*s)*(a+16*L₀*(c.descFactorial j:ℝ)):=by
 intro l
 obtain ⟨hd,_,_,hsize,_⟩:=L83_m24 hq
 let G:=Q.filter fun U=>¬ Disjoint U B
 have h1:(∑ U∈G,16*(U.card.descFactorial j:ℝ))≤16*L₀*(c.descFactorial j:ℝ):=by
  have ht (U) (hu:U∈G):16*(U.card.descFactorial j:ℝ)≤16*(c.descFactorial j:ℝ):=
   mul_le_mul_of_nonneg_left (cast_le.mpr
    (L83_m188 (hsize U (mem_filter.mp hu).1).2.2 j)) (by norm_num)
  have hh:=sum_le_sum ht
  rw[sum_const,nsmul_eq_mul] at hh
  refine hh.trans ?_
  rw[mul_left_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   ((L83_m192 hd B).trans hb) (by norm_num)) (cast_nonneg _)
 unfold G at h1
 rw[sum_filter] at h1
 simp only[l,add_mul (1+16*s),ite_mul,zero_mul,sum_add_distrib,←mul_sum]
 refine (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity:0≤1+16*s)) h1).trans ?_
 rw[mul_add (1+16*s)]
 exact add_le_add le_rfl (le_mul_of_one_le_left
  (by have h₀:0≤L₀:=(cast_nonneg _).trans hb; positivity) (by linarith))
include hn h u in
theorem L83_m194 {T:Block n} (ht:T.card=M)
  (t:ℝ) (ht':t≤M/2) (C:Block n→ℝ) (hc:∀ J,0≤C J)
  (hC:∀ J:Block n,
    16*K*((b-1:ℕ).descFactorial J.card:ℝ)≤C J ∨
    ∃ a:ℝ,(∀ Q∈shapes T K (b-1) r,(∑ U∈Q,(U.card.descFactorial J.card:ℝ))≤ a) ∧
    (1+16*((pairs J∩inside H).card:ℝ))*(a+16*t*((b-1:ℕ).descFactorial J.card:ℝ))≤C J)
  {Y:Fam n} (hd:disj Y) (hs:unionV Y⊆T) (hb:((unionV Y).card:ℝ)≤ t):
  let A:=shapes T K (b-1) r
  let μ:=fun Z:Fam n=>∑ Q∈A,if ∀ I∈Z,∃ U∈Q,I⊆U then partWeight b H Q else 0
  (M.descFactorial (unionV Y).card:ℝ)*μ Y ≤
   exp ((unionV Y).card*powN n (-47/100))*(∏ J∈Y,C J) *
    ∑ Q∈A,partWeight b H Q:=by
 intro A μ
 have hz:(∑ Q∈A,partWeight b H Q)=μ ∅:=by simp [μ]
 rw[hz]
 apply L83_m187 ht μ C hc _ t _ hd hs hb
 intro Z J hj hb'
 have hc' (Q:Fam n) (_:Q∈A) (hnq:partWeight b H Q≠0):capOK H Q:=by
  by_contra hh
  exact hnq (by rw[partWeight,if_neg hh])
 have he:=L83_m184 (T:=T) (A:=A) H (partWeight b H) (powN n (-47/100)) t
  (fun Q _=>L83_m2 _ _ _) (fun Q hq=>(L83_m24 hq).1) hc'
  (fun S hs x hx f hf hi=>L83_m174 hn h u ht S (hs.trans ht') hx f hf hi)
  Z J hj hb'
 rcases hC J with h₁|⟨a,h₁,h₂⟩
 ·apply he (fun _=>16) (fun _=> by norm_num) (fun _ _ _ _ _=> rfl) (fun _=>Or.inl le_rfl)
  intro Q hq
  rw[←mul_sum]
  refine le_trans ?_ h₁
  rw[mul_assoc]
  exact mul_le_mul_of_nonneg_left (L83_m189 hq J.card) (by norm_num)
 ·let B:=unionV Z
  let s:=((pairs J∩inside H).card:ℝ)
  let l:=fun U:Block n=>1+16*s+(if ¬ Disjoint U B then (16:ℝ) else 0)
  have hs':0≤ s:=cast_nonneg _
  refine he l (fun U=> by unfold l; split <;> linarith) ?_ ?_ _ ?_
  ·intro U v hv z hz
   have hv':=(mem_sdiff.mp hv).2
   have hz':=(mem_sdiff.mp hz).2
   have hh:Disjoint (U.map (Equiv.swap v z).toEmbedding) B↔Disjoint U B:=by
    simp only[disjoint_left]
    have hmem (a) (ha:a∈B):
      a∈U.map (Equiv.swap v z).toEmbedding↔a∈U:=by
     rw[mem_map_equiv]
     change Equiv.swap v z a∈U↔a∈U
     rw[Equiv.swap_apply_of_ne_of_ne (show a≠v from fun h=> hv' (h ▸ ha))
      (show a≠z from fun h=> hz' (h ▸ ha))]
    exact ⟨fun g a hua ha=> g ((hmem a ha).mpr hua) ha,
     fun g a hua ha=> g ((hmem a ha).mp hua) ha⟩
   simp only[l,hh]
  ·intro U
   by_cases hu:Disjoint U B
   ·by_cases hJ:Disjoint (pairs J) (inside H)
    ·exact Or.inr (Or.inl ⟨hu,hJ⟩)
    obtain ⟨v,hv,hv'⟩:=not_disjoint_iff.mp hJ
    have h3:1≤ s:=by
     unfold s
     exact_mod_cast (show 1≤(pairs J∩inside H).card from
      card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩)
    left
    unfold l
    split <;> linarith
   ·left
    unfold l
    rw[if_pos hu]
    linarith
  ·intro Q hq
   exact (L83_m193 hq B J.card s t a hs'
    ((cast_le.mpr (card_le_card subset_union_left)).trans hb')
    (h₁ Q hq)).trans h₂
theorem L83_m195 {P Q:Fam n} (hp:disj P) (hq:disj Q):
  let A:=(P×ˢQ).filter fun uv=>2≤(uv.1∩uv.2).card
  let C:=A.image (fun uv=> uv.1∩uv.2)
  disj C∧(∀ I∈C,2≤I.card∧(∃ U∈P,I⊆U)∧(∃ U∈Q,I⊆U)) ∧
  ((unionV C).card:ℝ)=∑ uv∈P×ˢQ,if 2≤(uv.1∩uv.2).card then
   ((uv.1∩uv.2).card:ℝ) else 0:=by
 intro A C
 have he {u v:Block n × Block n} (hu:u∈A) (hv:v∈A)
   {x:Fin n} (hx:x∈u.1∩u.2) (hy:x∈v.1∩v.2):u=v:=by
  obtain ⟨hu₁,hu₂⟩:=mem_product.mp (mem_filter.mp hu).1
  obtain ⟨hv₁,hv₂⟩:=mem_product.mp (mem_filter.mp hv).1
  obtain ⟨h₁,h₂⟩:=mem_inter.mp hx
  obtain ⟨h₃,h₄⟩:=mem_inter.mp hy
  exact Prod.ext (L83_m39 hp hu₁ hv₁ h₁ h₃) (L83_m39 hq hu₂ hv₂ h₂ h₄)
 have hd:disj C:=by
  intro U hu V hv hne
  obtain ⟨u,hu₀,rfl⟩:=mem_image.mp hu
  obtain ⟨v,hv₀,rfl⟩:=mem_image.mp hv
  exact disjoint_left.mpr fun _ hx hy=>
   hne (congrArg (fun p:Block n × Block n=> p.1∩p.2) (he hu₀ hv₀ hx hy))
 refine ⟨hd,?_,?_⟩
 ·intro I hi
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hi
  obtain ⟨hu,hc⟩:=mem_filter.mp hu
  obtain ⟨h₁,h₂⟩:=mem_product.mp hu
  exact ⟨hc,⟨_,h₁,inter_subset_left⟩,_,h₂,inter_subset_right⟩
 ·have hf:=L83_m41 hp hq
  unfold unionV C
  rw[card_biUnion (show (C:Set (Block n)).PairwiseDisjoint id from hd),cast_sum,
   sum_image hf,←sum_filter]
  rfl
theorem L83_m196 {Y:Fam n} (hd:disj Y):
  (unionV Y).card=∑ J∈Y,J.card:=
 card_biUnion (show (Y:Set (Block n)).PairwiseDisjoint id from hd)
theorem L83_m197 {Y:Fam n} (hd:disj Y) (C a:Block n→ℝ) (M:ℕ) (e:ℝ):
  (∏ J∈Y,a J*exp (J.card*e)*C J/(M:ℝ)^J.card) =
   (∏ J∈Y,a J)*exp ((unionV Y).card*e)*(∏ J∈Y,C J)/(M:ℝ)^(unionV Y).card:=by
 rw[L83_m196 hd,cast_sum,sum_mul,prod_div_distrib,prod_mul_distrib,
  prod_mul_distrib,exp_sum,prod_pow_eq_pow_sum]
theorem L83_m198 {α:Type} [DecidableEq α] (V:Finset α) (a:α→ℝ)
  (ha:∀ i,0≤ a i) (W u:ℝ) (hw:0≤W) (hu:(∑ i∈V,a i)≤ u):
  let w:=fun Y:Finset α=> if Y⊆V then (∏ i∈Y,a i)*W else 0
  0≤ w ∅∧w ∅=W∧∀ Y:Finset α,∀ U:Finset α,(∀ j∈U,j∉Y) →
   (∑ j∈U,w (insert j Y))≤ u*w Y:=by
 intro w
 have he:w ∅=W:=by simp [w]
 refine ⟨hw.trans he.ge,he,?_⟩
 intro Y U hU
 by_cases hY:Y⊆V
 ·have hm (j) (hj:j∈U):w (insert j Y)=if j∈V then a j*w Y else 0:=by
   simp [w,insert_subset_iff,hY,prod_insert (hU j hj),mul_assoc]
  rw[sum_congr rfl hm,←sum_filter,←sum_mul]
  have hsub:(U.filter fun j=> j∈V)⊆V:=fun _ h=>(mem_filter.mp h).2
  apply mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hsub
   (fun i _ _=> ha i)).trans hu)
  unfold w
  rw[if_pos hY]
  exact mul_nonneg (prod_nonneg (fun i _=> ha i)) hw
 ·simp [w,insert_subset_iff,hY]
theorem L83_m199 {M d:ℕ} (hm:(0:ℝ)<M)
  {a b μ W k e P:ℝ} (ha:0≤ a) (hμ:0≤μ)
  (h1:(M.descFactorial d:ℝ)*μ≤ exp (d*e)*P*W)
  (h2:(M:ℝ)^d≤ exp (k+d*b)*M.descFactorial d):
  a*μ≤ a*exp (d*(e+b))*P/(M:ℝ)^d*(exp k*W):=by
 rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 calc
  _≤ a*μ*(exp (k+d*b)*M.descFactorial d):=
   mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hμ)
  _=a*exp (k+d*b)*((M.descFactorial d:ℝ)*μ):=by ac_rfl
  _≤ a*exp (k+d*b)*(exp (d*e)*P*W):=
   mul_le_mul_of_nonneg_left h1 (by positivity)
  _=_:=by rw[mul_add (d:ℝ) e b,exp_add,exp_add]; ac_rfl
include hn h u in
theorem L83_m200 {T:Block n} (ht:T.card=M)
  (P:Fam n) (hp:disj P) (S:Finset (Fam n)) (hs:S⊆shapes T K (b-1) r)
  (t β κ m:ℝ) (ht':t≤M/2)
  (hsz:∀ Q∈S,(L83_m33 P Q)≤ t)
  (hfall:∀ j:ℕ,(j:ℝ)≤ t→(M:ℝ)^j≤ exp (κ+j*β)*M.descFactorial j)
  (C a:Block n→ℝ) (hc:∀ J,0≤C J) (ha:∀ J,0≤ a J)
  (hC:∀ J:Block n,
    16*K*((b-1:ℕ).descFactorial J.card:ℝ)≤C J ∨
    ∃ a:ℝ,(∀ Q∈shapes T K (b-1) r,(∑ U∈Q,(U.card.descFactorial J.card:ℝ))≤ a) ∧
    (1+16*((pairs J∩inside H).card:ℝ))*(a+16*t*((b-1:ℕ).descFactorial J.card:ℝ))≤C J)
  (hm:(∑ J∈(univ:Fam n) with 2≤J.card∧J⊆T∧∃ U∈P,J⊆U,
   a J*exp (J.card*(powN n (-47/100)+β))*C J/(M:ℝ)^J.card)≤ m):
  let A:=shapes T K (b-1) r
  let cells:=L83_m40 P
  ∃ w:Fam n→ℝ,0≤ w ∅∧w ∅≤ exp κ*(∑ Q∈A,partWeight b H Q) ∧
   (∀ Y:Fam n,(∑ j∈univ \ Y,w (insert j Y))≤ m*w Y) ∧
   ∀ Y:Fam n,(∏ j∈Y,a j)*(∑ Q∈S with Y⊆cells Q,partWeight b H Q)≤ w Y:=by
 intro A cells
 let V:=univ.filter fun J:Block n=>2≤J.card∧J⊆T∧∃ U∈P,J⊆U
 let W:=exp κ*(∑ Q∈A,partWeight b H Q)
 let g:=fun J:Block n=> a J*exp (J.card*(powN n (-47/100)+β))*C J/(M:ℝ)^J.card
 let w:=fun Y:Fam n=> if Y⊆V then (∏ J∈Y,g J)*W else 0
 have hw:0≤W:=mul_nonneg (exp_pos _).le (sum_nonneg (fun Q _=>L83_m2 _ _ _))
 have hg (J):0≤ g J:=div_nonneg
  (mul_nonneg (mul_nonneg (ha J) (exp_pos _).le) (hc J)) (by positivity)
 obtain ⟨h0,h1,h2⟩:=L83_m198 V g hg W m hw hm
 refine ⟨w,h0,h1.le,fun Y=> h2 Y _ (fun j hj=>(mem_sdiff.mp hj).2),?_⟩
 intro Y
 by_cases hy:(S.filter fun Q=>Y⊆cells Q).Nonempty
 ·obtain ⟨Q,hq⟩:=hy
  obtain ⟨hq,hy⟩:=mem_filter.mp hq
  have hq':=L83_m24 (hs hq)
  obtain ⟨hd,hg',he⟩:=L83_m195 hp hq'.1
  have hd':disj Y:=fun _ hu _ hv=> hd (hy hu) (hy hv)
  have hT (I) (hi:I∈Y):I⊆T:=by
   obtain ⟨U,hu,hi⟩:=(hg' I (hy hi)).2.2
   exact hi.trans (hq'.2.2.2.1 U hu).1
  have htY:unionV Y⊆T:=by
   intro v hv
   obtain ⟨I,hi,hv⟩:=mem_biUnion.mp hv
   exact hT I hi hv
  have hv:Y⊆V:=fun I hi=> mem_filter.mpr
   ⟨mem_univ _,(hg' I (hy hi)).1,hT I hi,(hg' I (hy hi)).2.1⟩
  have hy':unionV Y⊆unionV (cells Q):=by
   intro v hv
   obtain ⟨I,hi,hv⟩:=mem_biUnion.mp hv
   exact mem_biUnion.mpr ⟨I,hy hi,hv⟩
  have ht'': ((unionV Y).card:ℝ)≤ t:=
   (cast_le.mpr (card_le_card hy')).trans (he.le.trans (hsz Q hq))
  let μ:=∑ Q∈A,if ∀ I∈Y,∃ U∈Q,I⊆U then partWeight b H Q else 0
  have hμ:(∑ Q∈S with Y⊆cells Q,partWeight b H Q)≤μ:=by
   let D:=A.filter fun Q=>∀ I∈Y,∃ U∈Q,I⊆U
   have hh:μ=∑ Q∈D,partWeight b H Q:=by unfold D; rw[sum_filter]
   rw[hh]
   apply sum_le_sum_of_subset_of_nonneg _ (fun Q _ _=>L83_m2 _ _ _)
   intro Q hq
   obtain ⟨hq,hy⟩:=mem_filter.mp hq
   exact mem_filter.mpr ⟨hs hq,fun I hi=>
    ((L83_m195 hp (L83_m24 (hs hq)).1).2.1 I (hy hi)).2.2⟩
  have hμ':0≤μ:=(sum_nonneg (fun Q _=>L83_m2 _ _ _)).trans hμ
  have ha':0≤∏ J∈Y,a J:=prod_nonneg (fun J _=> ha J)
  unfold w g
  rw[if_pos hv,L83_m197 hd']
  have hM:(0:ℝ)<M:=by linarith only[(L83_m163 hn h u).1]
  exact (mul_le_mul_of_nonneg_left hμ ha').trans
   (L83_m199 hM ha' hμ' (L83_m194 hn h u ht t ht' C hc hC hd' htY ht'')
    (hfall _ ht''))
 ·rw[not_nonempty_iff_eq_empty.mp hy,sum_empty,mul_zero]
  unfold w
  split
  ·exact mul_nonneg (prod_nonneg (fun J _=> hg J)) hw
  ·exact le_rfl
theorem L83_m201 {P:Fam n} {R:Block n} {c:ℕ} (hp:P∈shapes R K c r)
  (T:Block n) (a:Block n→ℝ) (ha:∀ J,0≤ a J):
  let V:=(univ:Fam n).filter fun J=>2≤J.card∧J⊆T∧∃ U∈P,J⊆U
  (∑ J∈V,a J)≤∑ j∈Icc 2 c,∑ U∈P,∑ J∈(U∩T).powersetCard j,a J:=by
 intro V
 have hm (J:Block n) (hj:J∈V):J.card∈Icc 2 c:=by
  obtain ⟨_,h₂,_,U,hu,hju⟩:=mem_filter.mp hj
  exact mem_Icc.mpr ⟨h₂,(card_le_card hju).trans
   ((L83_m24 hp).2.2.2.1 U hu).2.2⟩
 rw[←sum_fiberwise_of_maps_to (g:=fun J:Block n=>J.card) hm]
 apply sum_le_sum
 intro j _
 let G:=fun U:Block n=>(U∩T).powersetCard j
 have hs:V.filter (fun J=>J.card=j)⊆P.biUnion G:=by
  intro J hj
  obtain ⟨hj,hc⟩:=mem_filter.mp hj
  obtain ⟨_,_,ht,U,hu,hju⟩:=mem_filter.mp hj
  exact mem_biUnion.mpr ⟨U,hu,mem_powersetCard.mpr
   ⟨fun v hv=> mem_inter.mpr ⟨hju hv,ht hv⟩,hc⟩⟩
 have hd:(P:Set (Block n)).PairwiseDisjoint G:=by
  intro U hu V hv hne
  apply disjoint_left.mpr
  intro J hj hj'
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp hj
  have ht:=(mem_powersetCard.mp hj').1
  have hj2:=(mem_Icc.mp (show j∈Icc 2 c by assumption)).1
  obtain ⟨v,hv'⟩:=card_pos.mp (show 0<J.card by omega)
  exact hne (L83_m39 (L83_m24 hp).1 hu hv (mem_inter.mp (hs hv')).1
   (mem_inter.mp (ht hv')).1)
 exact (sum_le_sum_of_subset_of_nonneg hs (fun J _ _=> ha J)).trans_eq
  (sum_biUnion hd)
theorem L83_m202 {P:Fam n} {R:Block n} {c:ℕ} (hp:P∈shapes R K c r)
  (T:Block n) (a:Block n→ℝ) (j:ℕ) (w:ℝ) (hw:0≤ w)
  (ha:∀ J:Block n,J.card=j→ a J≤ w):
  (∑ U∈P,∑ J∈(U∩T).powersetCard j,a J)≤K*(c.choose j:ℝ)*w:=by
 obtain ⟨_,_,hk,hs,_⟩:=L83_m24 hp
 have ht (U) (hu:U∈P):
   (∑ J∈(U∩T).powersetCard j,a J)≤(c.choose j:ℝ)*w:=by
  refine (sum_le_sum (fun J hj=> ha J (mem_powersetCard.mp hj).2)).trans ?_
  rw[sum_const,nsmul_eq_mul,card_powersetCard]
  exact mul_le_mul_of_nonneg_right (cast_le.mpr (choose_le_choose j
   ((card_le_card inter_subset_left).trans (hs U hu).2.2))) hw
 simpa only [sum_const,nsmul_eq_mul,hk,mul_assoc] using sum_le_sum ht
include hn h u in
theorem L83_m203:
  (0:ℝ)<K∧(K:ℝ)≤ n∧(0:ℝ)<M ∧
  log n-1≤ log M ∧
  3≤ b-1∧287/100*log n≤((b-1:ℕ):ℝ)∧((b-1:ℕ):ℝ)≤4*log n:=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have hk:(0:ℝ)<K:=cast_pos.mpr u.params.2.2.1
 have hM:=L83_m68 u
 have hM':(M:ℝ)≤ n:=cast_le.mpr u.params.2.1
 have hl':=log_le_log (show (0:ℝ)< n/2 by positivity)
  (show (n:ℝ)/2≤M by linarith)
 rw[log_div hp.ne' (by positivity)] at hl'
 have h1:=(le_div_iff₀ hk).mp (show 1≤M/(K:ℝ) by
  linarith only[(L83_m131 hn h u).1,(L83_m51 hn).1])
 have h2:287/100*log n≤((b-1:ℕ):ℝ):=by
  rw[cast_sub (L83_m64 hn h).1,cast_one]
  have h3:L n*log 2=log n:=
   L83_m12 n
  linarith only[h3,mul_le_mul_of_nonneg_left log_two_lt_d9.le
   (by linarith only[(L83_m51 hn).1]:0≤L n),hl,(L83_m54 hn h).2.2.1]
 refine ⟨hk,by linarith,L83_m69 hn u,by linarith only[hl',log_two_lt_d9],?_,h2,?_⟩
 ·exact_mod_cast (show (3:ℝ)≤((b-1:ℕ):ℝ) by linarith)
 ·exact L83_m84 hn h
theorem L83_m204 {j c:ℕ} (hj:j≤ c):
  (0:ℝ)< c.descFactorial j ∧
  log (c.choose j)+log (c.descFactorial j)≤2*j*log c:=by
 have hp:(0:ℝ)< c.descFactorial j:=by
  rw[descFactorial_eq_factorial_mul_choose,cast_mul]
  exact mul_pos (cast_pos.mpr (factorial_pos _)) (cast_pos.mpr (choose_pos hj))
 have h1:(c.choose j:ℝ)≤(c:ℝ)^j:=by exact_mod_cast choose_le_pow c j
 have h2:(c.descFactorial j:ℝ)≤(c:ℝ)^j:=by exact_mod_cast descFactorial_le_pow c j
 have h3:=log_le_log (cast_pos.mpr (choose_pos hj)) h1
 have h4:=log_le_log hp h2
 rw[log_pow] at h3 h4
 exact ⟨hp,by linarith⟩
include hn h hm u in
theorem L83_m205 {j:ℕ} (hj:2≤ j) (hc:j≤ b-1)
  (hl:(j:ℝ)≤3/2*L n):
  let c:=b-1
  let z:=log (c.choose j)+2*log K+log (c.descFactorial j) +
    d j*(log 2+powN n (-45/100))-j*log M+log n/100*j+log 16
  z≤25/1000*log n∧(3≤ j→ z≤-1/10*log n):=by
 intro c z
 obtain ⟨hk,hkn,_,hM,_⟩:=L83_m203 hn h u
 have hn':=(L83_m16 hn).1.2
 have hj':(2:ℝ)≤ j:=by exact_mod_cast hj
 have hd:2*d j≤(j:ℝ)^2:=by
  unfold d
  have he:2*j.choose 2≤ j^2:=by
   rw[choose_two_right,pow_two]
   exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact_mod_cast he
 have h16:log 16≤16:=log_le_self (by positivity)
 have hm':log c≤ log n/10000:=by
  unfold c
  linarith only[hn',(L83_m129 hn h hm u).2.2.2.1,(L83_m50 hn).2.2.1,(L83_m51 hn).2.1]
 have hj0:0≤(j:ℝ):=cast_nonneg _
 have h0:z≤2*log n-988/1000*j*log n+log 2/2*(j:ℝ)^2+17:=by
  unfold z c
  unfold c at hm'
  linarith only[(L83_m204 hc).2,log_le_log hk hkn,
   mul_le_mul_of_nonneg_left hm' hj0,mul_le_mul_of_nonneg_left hM hj0,
   mul_le_mul_of_nonneg_left hn' hj0,L83_m128 hn h hc,h16,
   mul_le_mul_of_nonneg_left hd (L83_m11.le:0≤ log 2)]
 by_cases hj3:3≤ j
 ·have h₁:(3:ℝ)≤ j:=by exact_mod_cast hj3
  have hh:L n*log 2=log n:=
   L83_m12 n
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) (sub_nonpos.mpr hl)
  have h₃:z≤-1/10*log n:=by
   linarith only[h0,hh,congrArg (fun x=>(j:ℝ)*x) hh,
    mul_le_mul_of_nonneg_right h₂ (L83_m11.le:0≤ log 2),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le hj0,
    mul_nonneg (sub_nonneg.mpr h₁) (show 0≤ log n by linarith only[hn']),
    mul_le_mul_of_nonneg_left hn' hj0,hn']
  exact ⟨by linarith only[h₃,hn'],fun _=> h₃⟩
 ·have h₂:(j:ℝ)=2:=by exact_mod_cast (show j=2 by omega)
  rw[h₂] at h0
  exact ⟨by linarith only[h0,hn',log_two_lt_d9],fun h'=>False.elim (hj3 h')⟩
include hn h hm u in
theorem L83_m206 {j v:ℕ} (hl:3/2*L n≤(j:ℝ))
  (hj:j≤ v) (hc:v≤ b-1):
  let c:=b-1
  let p:=log (v.choose j)+log K+log (c.descFactorial j) +
    d j*(log 2+powN n (-45/100))-j*log M
  p≤0 ∧
  let z:=p+log K+(4/100000)*j+log 16
  z≤19/100*log n∧(j< c→ z≤-1/10*log n):=by
 intro c p
 obtain ⟨hk,hkn,_,_,_,hcl,hcu⟩:=L83_m203 hn h u
 have hL:=(L83_m50 hn).1
 have hn':=(L83_m16 hn).1.2
 have hd:=(L83_m121 hn h hm u).2
 have h1:(1:ℝ)≤ j:=by linarith
 have h2:(j:ℝ)≤((b-1:ℕ):ℝ):=by exact_mod_cast hj.trans hc
 have h3:=L83_m130 hn h hm u (show 1≤ j by exact_mod_cast h1) hj hc
 have h4:p≤-283/1000*j-34/100*j*(((b-1:ℕ):ℝ)-j):=by
  have hj':(0:ℝ)≤ j:=cast_nonneg _
  have h₀:0≤ log 2*j:=mul_nonneg L83_m11.le hj'
  have h₁:=mul_le_mul_of_nonneg_right (show 20*log (L n)≤(j:ℝ)/1000 by
   linarith only[(L83_m50 hn).2.2.1,hl,hL])
   (show 0≤((b-1:ℕ):ℝ)-j+1 by linarith)
  unfold p c
  linarith only[h3,h₁,mul_le_mul_of_nonneg_right hd h₀,
   mul_le_mul_of_nonneg_right log_two_lt_d9.le hj',
   mul_le_mul_of_nonneg_right log_two_gt_d9.le
    (mul_nonneg hj' (sub_nonneg.mpr h2)),mul_nonneg hj' (sub_nonneg.mpr h2),hj']
 have h5:=log_le_log hk hkn
 have h6:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<16)
 have h8 (hj':j< c):p+log K+(4/100000)*j+log 16≤-1/10*log n:=by
  have h':(j:ℝ)+1≤((b-1:ℕ):ℝ):=by exact_mod_cast hj'
  have hL':=(L83_m53 hn).2
  linarith only[h4,h5,h6,hl,hL',hn',mul_le_mul_of_nonneg_left h' (cast_nonneg (α:=ℝ) j)]
 refine ⟨by linarith only[h4,h1,mul_nonneg (cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr h2)],?_⟩
 intro z
 refine ⟨?_,h8⟩
 unfold z
 rcases lt_or_eq_of_le (hj.trans hc) with hj'|hj'
 ·linarith only[h8 hj',hn']
 ·rw[hj'] at h4 ⊢
  linarith only[h4,hcl,h5,h6,hn']
include hn h hm u in
theorem L83_m207 {j:ℕ} (hj:2≤ j) (hc:j≤ b-1)
  (θ z:ℝ) (hθ:θ≤ log n/100)
  (hl:(j:ℝ)≤3/2*L n→25/1000≤ z∨3≤ j∧-1/10≤ z)
  (hu:3/2*L n≤(j:ℝ)→θ≤4/100000∧(19/100≤ z∨j< b-1∧-1/10≤ z)):
  let c:=b-1
  let t:=log 2+powN n (-45/100)
  (K:ℝ)*c.choose j*(exp (d j*t+θ*j)*(16*K*(c.descFactorial j:ℝ))/(M:ℝ)^j)
≤ powN n z:=by
 intro c t
 obtain ⟨hk,_,hM,_⟩:=L83_m203 hn h u
 obtain ⟨hp,hn'⟩:=(L83_m16 hn).1
 have hc':(0:ℝ)< c.choose j:=cast_pos.mpr (choose_pos hc)
 have hf:(0:ℝ)< c.descFactorial j:=(L83_m204 hc).1
 have he:0< exp (d j*t+θ*j):=exp_pos _
 rw[show powN n z=exp (log n*z) from rpow_def_of_pos hp _,
  ←log_le_log_iff (by positivity) (exp_pos _),log_exp,
  log_mul (by positivity) (by positivity),log_mul hk.ne' hc'.ne',
  log_div (by positivity) (by positivity),log_pow,
  log_mul he.ne' (by positivity),log_exp,log_mul (by positivity) hf.ne',
  log_mul (by positivity) hk.ne']
 have h0:0≤ log n:=by linarith
 unfold t c
 rcases le_total (j:ℝ) (3/2*L n) with h₁|h₁
 ·obtain ⟨hx,hy⟩:=L83_m205 hn h hm u hj hc h₁
  have h₂:=mul_le_mul_of_nonneg_right hθ (cast_nonneg (α:=ℝ) j)
  rcases hl h₁ with h₃|⟨hj',h₃⟩
  ·linarith only[hx,h₂,mul_le_mul_of_nonneg_left h₃ h0]
  ·linarith only[hy hj',h₂,mul_le_mul_of_nonneg_left h₃ h0]
 ·obtain ⟨_,hx,hy⟩:=L83_m206 hn h hm u h₁ hc le_rfl
  obtain ⟨h₂,h₃⟩:=hu h₁
  have h₄:=mul_le_mul_of_nonneg_right h₂ (cast_nonneg (α:=ℝ) j)
  rcases h₃ with h₃|⟨hj',h₃⟩
  ·linarith only[hx,h₄,mul_le_mul_of_nonneg_left h₃ h0]
  ·linarith only[hy hj',h₄,mul_le_mul_of_nonneg_left h₃ h0]
include hn h in
theorem L83_m208:
  powN n (-47/100)≤1/100000∧((b-1:ℕ):ℝ)≤ powN n (1/1000) ∧
  (((Icc 2 (b-1)).card):ℝ)≤ powN n (1/1000):=by
 obtain ⟨hp,hl⟩:=(L83_m16 hn).1
 have h₂:((b-1:ℕ):ℝ)≤ powN n (1/1000):=by
  linarith only[L83_m84 hn h,(L83_m14 hn).2,hl]
 refine ⟨?_,h₂,?_⟩
 ·have h₃:100000*powN n (-47/100)≤ powN n 0:=
   L83_m74 hn (by norm_num) (by norm_num)
  rw[show powN n 0=1 from rpow_zero _] at h₃
  linarith only[h₃]
 ·apply le_trans _ h₂
  apply cast_le.mpr
  rw[Nat.card_Icc]
  omega
include hn h hm u in
theorem L83_m209 {P:Fam n} {R:Block n}
  (hp:P∈shapes R K (b-1) r) (T:Block n) (γ β z:ℝ)
  (ht:γ+(powN n (-47/100)+β)≤4/100000)
  (a:Block n→ℝ) {j:ℕ} (hj:j∈Icc 2 (b-1))
  (hz:19/100≤ z∨3≤ j∧j< b-1∧-1/10≤ z)
  (ha:∀ J:Block n,J.card=j →
   a J≤(exp (d j*(log 2+powN n (-45/100))+γ*j)-1) *
   exp (j*(powN n (-47/100)+β))*(16*K*((b-1:ℕ).descFactorial j:ℝ))/(M:ℝ)^j):
  (∑ U∈P,∑ J∈(U∩T).powersetCard j,a J)≤ powN n z:=by
 let θ:=γ+(powN n (-47/100)+β)
 let t:=log 2+powN n (-45/100)
 let C:=16*K*((b-1:ℕ).descFactorial j:ℝ)
 let w:=exp (d j*t+θ*j)*C/(M:ℝ)^j
 obtain ⟨hj,hc⟩:=mem_Icc.mp hj
 have hw:0≤ w:=by unfold w C; positivity
 refine (L83_m202 hp T a j w hw ?_).trans (L83_m207 hn h hm u hj hc θ z
  (ht.trans (by linarith only[(L83_m16 hn).1.2])) ?_ ?_)
 ·intro J hJ
  refine (ha J hJ).trans ?_
  unfold w θ t C
  rw[add_mul γ,←add_assoc,exp_add (_+γ*j),mul_comm (powN n (-47/100)+β)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (exp_pos _).le)
   (by positivity)) (by positivity)
 ·intro _
  rcases hz with h'|⟨h₁,_,h₂⟩
  ·exact Or.inl (by linarith)
  ·exact Or.inr ⟨h₁,h₂⟩
 ·intro _
  exact ⟨ht,hz.imp_right (fun h'=> h'.2)⟩
theorem L83_m210 (j:ℕ) (γ:ℝ) (hg:0≤γ):
  0≤ exp (d j*(log 2+powN n (-45/100))+γ*j)-1:=by
 have hd:0≤ d j:=cast_nonneg _
 have ht:0≤ log 2:=L83_m11.le
 have hp:0≤ powN n (-45/100):=L83_m72 _ _
 exact sub_nonneg.mpr (one_le_exp (by positivity))
include hn h hm u in
theorem L83_m211 {T:Block n} (ht:T.card=M)
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  (S:Finset (Fam n)) (hs:S⊆shapes T K (b-1) r)
  (hsz:∀ Q∈S,(L83_m33 P Q)≤(M:ℝ)/100000):
  let A:=shapes T K (b-1) r
  let cells:=L83_m40 P
  let t:=log 2+powN n (-45/100)
  ∃ w:Fam n→ℝ,0≤ w ∅∧w ∅≤(∑ Q∈A,partWeight b H Q) ∧
   (∀ Y:Fam n,(∑ j∈univ \ Y,w (insert j Y))≤ powN n (1/5)*w Y) ∧
   ∀ Y:Fam n,(∏ j∈Y,(exp (d j.card*t+1/100000*j.card)-1)) *
    (∑ Q∈S with Y⊆cells Q,partWeight b H Q)≤ w Y:=by
 intro A cells t
 let a:=fun J:Block n=> exp (d J.card*t+1/100000*J.card)-1
 let C:=fun J:Block n=>16*K*((b-1:ℕ).descFactorial J.card:ℝ)
 have hM:=(L83_m203 hn h u).2.2.1
 have ha (J):0≤ a J:=L83_m210 (n:=n) J.card _ (by norm_num)
 have hc (J):0≤C J:=by unfold C; positivity
 have hf (j:ℕ) (hj:(j:ℝ)≤M/100000):
   (M:ℝ)^j≤ exp (0+j*(2/100000))*M.descFactorial j:=by
  rw[zero_add,mul_comm (j:ℝ)]
  exact L83_m113 hM hj
 have hz:=L83_m200 hn h u ht P (L83_m24 hp).1 S hs ((M:ℝ)/100000)
  (2/100000) 0 (powN n (1/5)) (by linarith) hsz hf C a hc ha (fun _=>Or.inl le_rfl)
 simp only[exp_zero,one_mul] at hz
 apply hz
 let F:=fun J:Block n=> a J*exp (J.card*(powN n (-47/100)+2/100000))*C J/(M:ℝ)^J.card
 have hF (J):0≤F J:=div_nonneg
  (mul_nonneg (mul_nonneg (ha J) (exp_pos _).le) (hc J)) (by positivity)
 refine (L83_m201 hp T F hF).trans ?_
 have h1 (j) (hj:j∈Icc 2 (b-1)):=
  L83_m209 hn h hm u hp T (1/100000) (2/100000) (19/100)
   (by linarith only[(L83_m208 hn h).1]) F hj (Or.inl le_rfl)
   (fun J he=> by unfold F a C t; rw[he])
 refine (sum_le_sum h1).trans ?_
 rw[sum_const,nsmul_eq_mul]
 refine (mul_le_mul_of_nonneg_right (L83_m208 hn h).2.2
  (L83_m72 n (19/100))).trans ?_
 rw[L83_m59 hn]
 exact L83_m15 hn (by norm_num)
include hn in
theorem L83_m212 {x y:ℝ} (h:x+1/1000≤ y):
  1000*powN n x≤ powN n y:=by
 exact L83_m74 hn h (by norm_num)
include hn h in
theorem L83_m213 {j:ℕ} (hj:j≤ b-1):
  exp (d j*powN n (-45/100)+j*powN n (-47/100)) ≤
   1+powN n (-4/10)/2:=by
 have ha (x:ℝ):0≤ powN n x:=L83_m72 _ _
 have h1:(j:ℝ)≤ powN n (1/1000):=
  (cast_le.mpr hj).trans (L83_m208 hn h).2.1
 have h2:d j≤ powN n (1/1000)*powN n (1/1000):=by
  rw[←sq]
  exact le_trans (L83_m57 j)
   (pow_le_pow_left₀ (cast_nonneg _) h1 _)
 rw[L83_m59 hn] at h2
 have h3:=mul_le_mul_of_nonneg_right h2 (ha (-45/100))
 have h4:=mul_le_mul_of_nonneg_right h1 (ha (-47/100))
 rw[L83_m59 hn] at h3 h4
 have h5:=L83_m212 hn (by norm_num:
  (1:ℝ)/1000+1/1000+-45/100+1/1000≤-4/10)
 have h6:=L83_m212 hn (by norm_num:(1:ℝ)/1000+-47/100+1/1000≤-4/10)
 let z:=d j*powN n (-45/100)+j*powN n (-47/100)
 have hz:0≤ z:=add_nonneg (mul_nonneg (cast_nonneg _) (ha _))
  (mul_nonneg (cast_nonneg _) (ha _))
 have hz':4*z≤ powN n (-4/10):=by unfold z; linarith only[h3,h4,h5,h6,ha (-4/10)]
 have hs:=(L83_m15 hn (show (-4:ℝ)/10≤0 by norm_num)).trans (rpow_zero _).le
 exact (L83_m18 hz (by linarith only[hz',hs])).trans (by linarith only[hz'])
theorem L83_m214 {x y a b f X D E:ℝ}
  (hx:0≤ x) (hy:0≤ y) (ha:0≤ a) (hb:0≤ b)
  (hx':x≤X) (hy':y≤X) (ha':a≤D) (hb':b≤D)
  (hd:D≤X) (he:0≤E) (hf:f≤1+E):
  f*((x+a)*(y+b))≤ x*y+(E*(2*X)*(2*X)+3*D*X):=by
 have hX:=hx.trans hx'
 have hD:=ha.trans ha'
 have h1:=mul_le_mul (show x+a≤2*X by linarith) (show y+b≤2*X by linarith)
  (add_nonneg hy hb) (by positivity)
 have h2:=mul_le_mul_of_nonneg_left h1 he
 have h3:=mul_le_mul_of_nonneg_right hf (mul_nonneg (add_nonneg hx ha) (add_nonneg hy hb))
 linarith only[h2,h3,mul_le_mul hx' hb' hb hX,mul_le_mul ha' hy' hy hD,
  mul_le_mul ha' (hb'.trans hd) hb hD]
include hn in
theorem L83_m215 {x y a b f v:ℝ}
  (hx:0≤ x) (hy:0≤ y) (ha:0≤ a) (hb:0≤ b)
  (hx':x≤ powN n (101/100)) (hy':y≤ powN n (101/100))
  (ha':a≤ powN n (6/10)) (hb':b≤ powN n (6/10))
  (hf:f≤1+powN n (-4/10)) (hv:powN n (182/100)≤ v):
  f*((x+a)*(y+b))/v≤ x*y/v+powN n (-1/10):=by
 have hp (x:ℝ):0< powN n x:=rpow_pos_of_pos (L83_m16 hn).1.1 _
 have hv':=(hp _).trans_le hv
 have hh:=L83_m214 hx hy ha hb hx' hy' ha' hb' (L83_m15 hn (by norm_num)) (hp _).le hf
 rw[show powN n (-4/10)*(2*powN n (101/100))*(2*powN n (101/100)) =
   4*(powN n (-4/10)*powN n (101/100)*powN n (101/100)) by ring,
  mul_assoc 3,L83_m59 hn,L83_m59 hn,L83_m59 hn] at hh
 have h1:=mul_le_mul_of_nonneg_left hv (hp (-1/10)).le
 rw[L83_m59 hn] at h1
 have h2:=L83_m212 hn (show (-4:ℝ)/10+101/100+101/100+1/1000≤-1/10+182/100 by norm_num)
 have h3:=L83_m212 hn (show (6:ℝ)/10+101/100+1/1000≤-1/10+182/100 by norm_num)
 rw[div_le_iff₀ hv',add_mul _ _ v,div_mul_cancel₀ _ hv'.ne']
 linarith only[hh,h1,h2,h3,hv',(hp (-1/10+182/100)).le]
theorem L83_m216 {U J:Block n} {j:ℕ} (hu:U.card≤ j)
  (hj:J∈U.powersetCard j):J=U:=by
 obtain ⟨hs,hc⟩:=mem_powersetCard.mp hj
 exact eq_of_subset_of_card_le hs (hu.trans_eq hc.symm)
theorem L83_m217 {U T:Block n} {c:ℕ} (hu:U.card≤ c):
  (U∩T).powersetCard c=if U.card=c∧U⊆T then {U} else ∅:=by
 ext J
 split
 next h=>
  rw[mem_singleton]
  constructor
  ·intro hj
   obtain ⟨hs,hc⟩:=mem_powersetCard.mp hj
   exact eq_of_subset_of_card_le (hs.trans inter_subset_left) (hu.trans_eq hc.symm)
  ·rintro rfl
   exact mem_powersetCard.mpr ⟨fun _ hx=> mem_inter.mpr ⟨hx,h.2 hx⟩,h.1⟩
 next h=>
  simp only[notMem_empty,iff_false]
  intro hj
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp hj
  have he:=eq_of_subset_of_card_le (hs.trans inter_subset_left) (hu.trans_eq hc.symm)
  subst J
  exact h ⟨hc,hs.trans inter_subset_right⟩
theorem L83_m218 (P H:Fam n) (T:Block n) (hp:disj P):
  (∑ U∈P,∑ J∈(U∩T).powersetCard 2,(1+16*((pairs J∩inside H).card:ℝ))) ≤
   ((inside P∩pairs T).card:ℝ)+16*Ipair H P:=by
 unfold Ipair
 rw[inter_comm (inside H),L83_m30 hp,L83_m30 hp,mul_sum,←sum_add_distrib]
 apply sum_le_sum
 intro U _
 rw[L83_m31,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
  card_powersetCard,←mul_sum]
 refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
 have hh (J:Block n) (hj:J∈(U∩T).powersetCard 2):
   ((pairs J∩inside H).card:ℝ)=if J∈inside H then 1 else 0:=by
  have h2:=(mem_powersetCard.mp hj).2
  have he:pairs J={J}:=by
   ext e
   rw[mem_singleton]
   exact ⟨fun he=>L83_m216 h2.le he,fun he=>
    mem_powersetCard.mpr ⟨he.subset,(congrArg card he).trans h2⟩⟩
  by_cases h:J∈inside H <;> simp [he,h]
 rw[sum_congr rfl hh,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 apply cast_le.mpr (card_le_card _)
 intro J hj
 obtain ⟨hj,hf⟩:=mem_filter.mp hj
 obtain ⟨hs,hc⟩:=mem_powersetCard.mp hj
 exact mem_inter.mpr ⟨mem_powersetCard.mpr
  ⟨hs.trans inter_subset_left,hc⟩,hf⟩
theorem L83_m219 {P:Fam n} {R:Block n} {c:ℕ} (hp:P∈shapes R K c r)
  (T:Block n) (H:Fam n):
  (∑ U∈P,∑ J∈(U∩T).powersetCard c,(1+16*((pairs J∩inside H).card:ℝ))) ≤
   countIn c P T+16*Ipair H P:=by
 obtain ⟨hd,_,_,hs,_⟩:=L83_m24 hp
 unfold Ipair countIn
 rw[inter_comm (inside H),L83_m30 hd,L7,mul_sum,←sum_add_distrib]
 apply sum_le_sum
 intro U hu
 rw[L83_m217 (hs U hu).2.2]
 by_cases h:U.card=c∧U⊆T
 ·simp [h]
 ·simp only[if_neg h,sum_empty,zero_add]
  positivity
theorem L83_m220 {P H:Fam n} {T:Block n} {j:ℕ}
  (g:Block n→ℝ) (w s:ℝ) (hw:0≤ w)
  (hg:∀ J:Block n,J.card=j→ g J=w*(1+16*((pairs J∩inside H).card:ℝ)))
  (hs:(∑ U∈P,∑ J∈(U∩T).powersetCard j,(1+16*((pairs J∩inside H).card:ℝ)))≤ s):
  (∑ U∈P,∑ J∈(U∩T).powersetCard j,g J)≤ w*s:=by
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs hw)
 simp only[mul_sum]
 apply sum_congr rfl
 intro U _
 apply sum_congr rfl
 intro J hj
 exact hg J (mem_powersetCard.mp hj).2
include hn h in
theorem L83_m221 (hj:2≤ b-1):
  (exp (d 2*(log 2+powN n (-45/100)))-1) *
   exp (2*powN n (-47/100))≤1+powN n (-4/10):=by
 have hd:d 2=1:=by norm_num [d]
 have h1:=L83_m213 hn h hj
 rw[hd,one_mul,cast_ofNat,exp_add] at h1
 have h2:=one_le_exp (show 0≤2*powN n (-47/100) from
  mul_nonneg (by norm_num) (rpow_nonneg (cast_nonneg _) _))
 rw[hd,one_mul,exp_add,exp_log (by positivity)]
 linarith only[h1,h2]
theorem L83_m222 {c M:ℕ} (hm:(0:ℝ)<M) (hv:0< nu M c):
  exp (d c*log 2)*c.descFactorial c/(M:ℝ)^c≤1/nu M c:=by
 rw[div_le_div_iff₀ (by positivity) hv,one_mul]
 unfold nu
 rw[rpow_def_of_pos (by norm_num),mul_neg,exp_neg,mul_comm (log 2)]
 have h1:(c.descFactorial c:ℝ)*M.choose c≤(M:ℝ)^c:=by
  rw[descFactorial_eq_factorial_mul_choose,Nat.choose_self,mul_one,mul_comm]
  exact_mod_cast (L83_m76 M c).2
 refine le_trans (le_of_eq ?_) h1
 field_simp
include hn h hm u in
theorem L83_m223:
  let c:=b-1
  let v:=nu M c
  powN n (182/100)≤ v∧powN n (182/100)≤(M:ℝ)^2 ∧
  (46/100< y→(n:ℝ)*n/v≤ powN n (-16/1000)):=by
 intro c v
 have h1:=L83_m80 hn h hm u
 have hv:powN n (182/100)≤ v:=L83_m81 hn h hm u
 have hp:=(L83_m16 hn).1.1
 refine ⟨hv,?_,?_⟩
 ·have hM:=L83_m68 u
  have hx:=L83_m212 hn (by norm_num:(182:ℝ)/100+1/1000≤2)
  rw[show powN n 2=(n:ℝ)^2 from rpow_two _] at hx
  linarith only[hx,pow_le_pow_left₀ (by positivity) hM 2,sq_nonneg (M:ℝ)]
 ·intro hy
  have he:lam y=442/1000:=by
   have h₂:¬ y≤75/1000:=by linarith
   have h₃:¬ y≤16/100:=by linarith
   have h₄:¬ y≤25/100:=by linarith
   have h₅:¬ y≤33/100:=by linarith
   have h₆:¬ y≤40/100:=by linarith
   simp only[lam,row,if_neg h₂,if_neg h₃,if_neg h₄,if_neg h₅,if_neg h₆,if_neg (not_le.mpr hy)]
   norm_num
  apply (div_le_iff₀ ((rpow_pos_of_pos hp _).trans_le hv)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (rpow_nonneg hp.le _))
  rw[L83_m59 hn,←sq,←show powN n 2=(n:ℝ)^2 from rpow_two _]
  exact L83_m15 hn (by linarith)
include hn h u in
theorem L83_m224 {P:Fam n} {R:Block n}
  (hp:P∈shapes R K (b-1) r) (ha:admB b H P) (T:Block n):
  let c:=b-1
  let X:=powN n (101/100)
  let D:=powN n (6/10)
  let z:=powN n (23/100)
  let f:=edgesIn c r
  ((inside P∩pairs T).card:ℝ)≤X∧2*f≤X∧countIn c P T≤ n ∧
   (r c:ℝ)≤ n∧16*Ipair H P≤D∧16*z≤D ∧
   16*z*(c.descFactorial 2:ℝ)≤D:=by
 intro c X D z f
 have hc:=(L83_m208 hn h).2.1
 have hh:=L83_m67 u.prof.1 (L83_m70 hn u).2.2
 have h₁:=mul_le_mul hc (show (M:ℝ)≤ n by exact_mod_cast u.params.2.1)
  (cast_nonneg _) (rpow_nonneg (cast_nonneg _) _)
 rw[←show powN n 1=n from rpow_one _,L83_m59 hn] at h₁
 have h₂:2*f≤X:=
  (mul_le_mul_of_nonneg_left (hh.1.trans h₁) zero_le_two).trans
   (L83_m74 hn (by norm_num) (by norm_num))
 have h₃:16*z≤D:=L83_m74 hn (by norm_num) (by norm_num)
 obtain ⟨hd,_,hk,_,_⟩:=L83_m24 hp
 refine ⟨?_,h₂,?_,hh.2.trans (cast_le.mpr u.params.2.1),?_,h₃,?_⟩
 ·have h4:((inside P∩pairs T).card:ℝ)≤ f:=by
   rw[L83_m30 hd]
   unfold f edgesIn
   rw[←L83_m26 hp d]
   apply sum_le_sum
   exact fun U _=>(cast_le.mpr (card_le_card inter_subset_left)).trans_eq
    (by rw[pairs,card_powersetCard]; rfl)
  linarith only[h4,h₂,cast_nonneg (α:=ℝ) (inside P∩pairs T).card]
 ·unfold countIn
  rw[L7]
  refine le_trans ?_ (L83_m203 hn h u).2.1
  have hfi (J:Block n) (_:J∈P):@ite ℝ (J.card=c∧J⊆T) (Classical.propDecidable _) 1 0≤1:=by split <;> norm_num
  simpa only [sum_const,nsmul_eq_mul,mul_one,hk] using sum_le_sum hfi
 ·exact (mul_le_mul_of_nonneg_left ha.2.1 (by positivity:(0:ℝ)≤16)).trans
   (L83_m74 hn (by norm_num) (by norm_num))
 ·have h4:(c.descFactorial 2:ℝ)≤ powN n (1/1000)^2:=
   (show (c.descFactorial 2:ℝ)≤(c:ℝ)^2 by exact_mod_cast descFactorial_le_pow c 2).trans
    (pow_le_pow_left₀ (cast_nonneg _) hc _)
  unfold z D
  have h5:=mul_le_mul_of_nonneg_left h4
   (L83_m72 n (23/100))
  rw[sq,L83_m59 hn,L83_m59 hn] at h5
  rw[mul_assoc]
  exact (mul_le_mul_of_nonneg_left h5 (by positivity:(0:ℝ)≤16)).trans
   (L83_m74 hn (by norm_num) (by norm_num))
include hn h hm u in
theorem L83_m225 {P:Fam n} {R:Block n}
  (hp:P∈shapes R K (b-1) r) (ha:admB b H P) (T:Block n)
  (g:Block n→ℝ)
  (hg:∀ J:Block n,J.card=2 →
   let c:=b-1
   g J=(exp (d 2*(log 2+powN n (-45/100)))-1) *
    exp (2*powN n (-47/100))*((1+16*((pairs J∩inside H).card:ℝ)) *
     (2*edgesIn c r+16*powN n (23/100)*(c.descFactorial 2:ℝ)))/(M:ℝ)^2):
  (∑ U∈P,∑ J∈(U∩T).powersetCard 2,g J) ≤
   edgesIn (b-1) r/d M*((inside P∩pairs T).card:ℝ)+powN n (-1/10):=by
 let c:=b-1
 let f:=edgesIn c r
 let x:=((inside P∩pairs T).card:ℝ)
 let a:=16*Ipair H P
 let e:=16*powN n (23/100)*(c.descFactorial 2:ℝ)
 let k₂:=(exp (d 2*(log 2+powN n (-45/100)))-1) *
  exp (2*powN n (-47/100))
 let w:=k₂*(2*f+e)/(M:ℝ)^2
 have hf:0≤ f:=sum_nonneg fun _ _=>
  mul_nonneg (cast_nonneg _) (cast_nonneg _)
 have he:0≤ e:=mul_nonneg
  (mul_nonneg (by norm_num) (rpow_nonneg (cast_nonneg _) _)) (cast_nonneg _)
 have hx:0≤ x:=cast_nonneg _
 have ha':0≤ a:=mul_nonneg (by positivity) (cast_nonneg _)
 have hk₂:0≤ k₂:=by
  apply mul_nonneg _ (exp_pos _).le
  simpa only [zero_mul,add_zero] using L83_m210 (n:=n) 2 0 le_rfl
 have hw:0≤ w:=by unfold w; positivity
 obtain ⟨h1,h2,_,_,h3,_,h4⟩:=L83_m224 hn h u hp ha T
 have hj:2≤ b-1:=le_trans (Nat.le_succ 2) (L83_m203 hn h u).2.2.2.2.1
 have h5:=L83_m215 hn hx (by positivity:0≤2*f) ha' he h1 h2 h3 h4
  (L83_m221 hn h hj) (L83_m223 hn h hm u).2.1
 have hm':=(L83_m203 hn h u).2.2.1
 have hd:=(L83_m70 hn u).2.1
 have h6:x*(2*f)/(M:ℝ)^2≤ f/d M*x:=by
  rw[div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hd]
  have h7:2*d M≤(M:ℝ)^2:=by
   unfold d
   exact_mod_cast (show 2*M.choose 2≤M^2 by
    rw[choose_two_right,pow_two]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  linarith only[mul_le_mul_of_nonneg_left h7 (mul_nonneg hx hf)]
 refine (L83_m220 g w _ hw ?_ (L83_m218 P H T (L83_m24 hp).1)).trans ?_
 ·intro J hj'
  rw[hg J hj']
  unfold w k₂ f c e
  ring
 ·change w*(x+a)≤ f/d M*x+_
  refine le_trans (le_of_eq ?_) (h5.trans (add_le_add h6 le_rfl))
  change w*(x+a)=k₂*((x+a)*(2*f+e))/(M:ℝ)^2
  unfold w
  ring
include hn h hm u in
theorem L83_m226 {P:Fam n} {R:Block n}
  (hp:P∈shapes R K (b-1) r) (ha:admB b H P) (T:Block n)
  (g:Block n→ℝ)
  (hg:∀ J:Block n,J.card=b-1 →
   let c:=b-1
   g J=(exp (d c*(log 2+powN n (-45/100)))-1) *
    exp (c*powN n (-47/100))*((1+16*((pairs J∩inside H).card:ℝ)) *
     ((r c:ℝ)*(c.descFactorial c:ℝ)+16*powN n (23/100)*(c.descFactorial c:ℝ)))/(M:ℝ)^c):
  let c:=b-1
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  (∑ U∈P,∑ J∈(U∩T).powersetCard c,g J) ≤
   q*countIn c P T+powN n (-16/1000)+powN n (-1/10):=by
 intro c q
 let V:=nu M c
 let X:=countIn c P T
 let B:=(r c:ℝ)
 let a:=16*Ipair H P
 let e:=16*powN n (23/100)
 let t:=log 2+powN n (-45/100)
 let z:=exp (d c*powN n (-45/100)+c*powN n (-47/100))
 let F:=exp (d c*log 2)*(c.descFactorial c:ℝ)/(M:ℝ)^c
 let w:=(exp (d c*t)-1)*exp (c*powN n (-47/100))*
  (B*(c.descFactorial c:ℝ)+e*(c.descFactorial c:ℝ))/(M:ℝ)^c
 have hx:0≤X:=cast_nonneg _
 have hb:0≤B:=cast_nonneg _
 have he:0≤ e:=mul_nonneg (by norm_num) (rpow_nonneg (cast_nonneg _) _)
 have ha':0≤ a:=mul_nonneg (by positivity) (cast_nonneg _)
 have h0:0≤ exp (d c*t)-1:=by
  simpa only [zero_mul,add_zero] using L83_m210 (n:=n) c 0 le_rfl
 have hw:0≤ w:=by unfold w; positivity
 obtain ⟨_,_,h1,h2,h3,h4,_⟩:=L83_m224 hn h u hp ha T
 obtain ⟨hv,_,hV⟩:=L83_m223 hn h hm u
 have hv':0<V:=(rpow_pos_of_pos (L83_m16 hn).1.1 _).trans_le hv
 have h5:z≤1+powN n (-4/10):=by
  have hh:z≤1+powN n (-4/10)/2:=L83_m213 hn h le_rfl
  linarith only[hh,show 0≤ powN n (-4/10) from rpow_nonneg (cast_nonneg _) _]
 have h6:(n:ℝ)≤ powN n (101/100):=by
  rw[←show powN n 1=n from rpow_one _]
  exact L83_m15 hn (by norm_num)
 have h7:=L83_m215 hn hx hb ha' he (h1.trans h6) (h2.trans h6) h3 h4 h5 hv
 have h8:X*B/V≤ q*X+powN n (-16/1000):=by
  unfold q
  split
  next=>
   refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (rpow_nonneg (cast_nonneg _) _))
   unfold B V
   ring
  next h=>
   rw[zero_mul,zero_add]
   exact (div_le_div_of_nonneg_right (mul_le_mul h1 h2 hb (cast_nonneg _)) hv'.le).trans
    (hV (lt_of_not_ge h))
 refine (L83_m220 g w _ hw ?_ (L83_m219 hp T H)).trans ?_
 ·intro J hj'
  rw[hg J hj']
  unfold w B t e c
  ring
 ·change w*(X+a)≤ q*X+_+_
  refine le_trans ?_ (h7.trans (add_le_add h8 le_rfl))
  have hz:0≤ z:=(exp_pos _).le
  have h9:w≤ z*(B+e)*F:=by
   unfold w
   refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (exp_pos _).le)
    (by positivity)) (by positivity)) (le_of_eq ?_)
   unfold t z F
   rw[mul_add (d c),exp_add,exp_add]
   ring
  refine (mul_le_mul_of_nonneg_right h9 (add_nonneg hx ha')).trans ?_
  have h10:F≤1/V:=L83_m222 (L83_m203 hn h u).2.2.1 hv'
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 (by positivity:
   0≤ z*(B+e))) (add_nonneg hx ha')).trans_eq ?_
  ring
include hn h in
theorem L83_m227 (a q:ℝ) (g:ℕ→ℝ)
  (h₂:g 2≤ a+powN n (-1/10)) (hc:g (b-1)≤ q+powN n (-16/1000)+powN n (-1/10))
  (hj:∀ j∈Icc 2 (b-1),3≤ j→ j< b-1→ g j≤ powN n (-1/10))
  (hb:3≤ b-1):
  (∑ j∈Icc 2 (b-1),g j)≤ a+q+powN n (-1/100)/2:=by
 let I:=Icc 2 (b-1)
 have ha (j) (hij:j∈I):g j≤(if j=2 then a else 0) +
   (if j=b-1 then q+powN n (-16/1000) else 0)+powN n (-1/10):=by
  have hu:=mem_Icc.mp hij
  by_cases h1:j=2
  ·subst j
   simpa [show 2≠b-1 by omega] using h₂
  by_cases h2:j=b-1
  ·subst j
   simpa [h1] using hc
  simpa [h1,h2] using hj j hij (by omega) (by omega)
 refine (sum_le_sum ha).trans ?_
 rw[sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
  if_pos (show 2∈I from mem_Icc.mpr ⟨le_rfl,by omega⟩),
  if_pos (show b-1∈I from mem_Icc.mpr ⟨by omega,le_rfl⟩),
  sum_const,nsmul_eq_mul]
 have ht:=mul_le_mul_of_nonneg_right (L83_m208 hn h).2.2
  (L83_m72 n (-1/10))
 rw[L83_m59 hn] at ht
 unfold I
 linarith only[ht,L83_m212 hn (by norm_num:(-16:ℝ)/1000+1/1000≤-1/100),
  L83_m212 hn (by norm_num:(1:ℝ)/1000+-1/10+1/1000≤-1/100),(L83_m16 hn).2.1]
include hn u in
theorem L83_m228:
  powN n (23/100)≤(M:ℝ)/2:=by
 have ht:=L83_m212 hn (by norm_num:(23:ℝ)/100+1/1000≤1)
 rw[show powN n 1=n from rpow_one _] at ht
 have hM:=L83_m68 u
 linarith only[ht,hM,cast_nonneg (α:=ℝ) n]
include hn h hm u in
theorem L83_m229 {T:Block n} (ht:T.card=M)
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (ha:admB b H P)
  (S:Finset (Fam n)) (hs:S⊆shapes T K (b-1) r)
  (hsz:∀ Q∈S,(L83_m33 P Q)≤ powN n (23/100)):
  let c:=b-1
  let A:=shapes T K c r
  let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
  let m:=edgesIn c r/d M*((inside P∩pairs T).card:ℝ)+q*countIn c P T
  let cells:=L83_m40 P
  let t:=log 2+powN n (-45/100)
  let s:=powN n (-1/100)
  ∃ w:Fam n→ℝ,0≤ w ∅∧w ∅≤ exp (s/2)*(∑ Q∈A,partWeight b H Q) ∧
   (∀ Y:Fam n,(∑ j∈univ \ Y,w (insert j Y))≤(m+s/2)*w Y) ∧
   ∀ Y:Fam n,(∏ j∈Y,(exp (d j.card*t)-1)) *
    (∑ Q∈S with Y⊆cells Q,partWeight b H Q)≤ w Y:=by
 intro c A q m cells t s
 let a:=fun J:Block n=> exp (d J.card*t)-1
 let z:=powN n (23/100)
 let f:=edgesIn c r
 let C:=fun J:Block n=>
  let j:=J.card
  let p:=1+16*((pairs J∩inside H).card:ℝ)
  if j=2 then p*(2*f+16*z*(c.descFactorial 2:ℝ))
  else if j=c then p*(r c*(c.descFactorial c:ℝ)+16*z*(c.descFactorial c:ℝ))
  else 16*K*(c.descFactorial j:ℝ)
 have hz:0≤ z:=rpow_nonneg (cast_nonneg _) _
 have hf:0≤ f:=sum_nonneg fun _ _=>
  mul_nonneg (cast_nonneg _) (cast_nonneg _)
 have hC (J:Block n):0≤C J:=by
  dsimp only[C]
  split
  ·positivity
  ·split <;> positivity
 have hA (J:Block n):0≤ a J:=by
  simpa only [zero_mul,add_zero] using L83_m210 (n:=n) J.card 0 le_rfl
 have hc:3≤ c:=(L83_m203 hn h u).2.2.2.2.1
 have hfall (j:ℕ) (hj:(j:ℝ)≤ z):
   (M:ℝ)^j≤ exp (s/2+j*0)*M.descFactorial j:=by
  rw[mul_zero,add_zero]
  exact L83_m112 hn u hj
 refine L83_m200 hn h u ht P (L83_m24 hp).1 S hs z 0 (s/2) (m+s/2)
  (L83_m228 hn u) hsz hfall C a hC hA ?_ ?_
 ·intro J
  dsimp only[C]
  by_cases h2:J.card=2
  ·right
   rw[h2,if_pos rfl]
   exact ⟨2*f,fun Q hq=>(L83_m191 hq (L83_m70 hn u).2.2).1.le,le_rfl⟩
  rw[if_neg h2]
  by_cases h3:J.card=c
  ·right
   rw[h3,if_pos rfl]
   exact ⟨(r c:ℝ)*(c.descFactorial c:ℝ),
    fun Q hq=>(L83_m191 hq (L83_m70 hn u).2.2).2.le,le_rfl⟩
  rw[if_neg h3]
  exact Or.inl le_rfl
 ·let F:=fun J:Block n=> a J*exp (J.card*(powN n (-47/100)+0))*C J/(M:ℝ)^J.card
  have hF (J):0≤F J:=div_nonneg
   (mul_nonneg (mul_nonneg (hA J) (exp_pos _).le) (hC J)) (by positivity)
  refine (L83_m201 hp T F hF).trans ?_
  refine L83_m227 hn h _ _ _ (L83_m225 hn h hm u hp ha T F ?_)
   (L83_m226 hn h hm u hp ha T F ?_) ?_ hc
  ·intro J he
   simp only[F,a,C,he,if_true,add_zero,cast_ofNat,t,c,z,f]
  ·intro J he
   change J.card=c at he
   have hne:c≠2:=by omega
   simp only[F,a,C,he,if_neg hne,if_true,add_zero,t,z]
   rfl
  ·intro j hj h2 h3
   refine L83_m209 hn h hm u hp T 0 0 (-1/10)
    (by linarith only[(L83_m208 hn h).1]) F hj (Or.inr ⟨h2,h3,le_rfl⟩) ?_
   intro J he
   have hne:j≠2:=by omega
   simp only[F,a,C,he,if_neg hne,if_neg (show j≠c from ne_of_lt h3),zero_mul,add_zero]
   exact le_rfl
theorem L83_m230 {P:Fam n} (hp:disj P) (j:ℕ) (hj:2≤ j)
  {U J:Block n} (hu:U∈P) (hs:J⊆U) (hc:J.card=j) (b:ℕ):
  (∑ V∈P,if J⊆V then 1/((b:ℝ)*V.card.choose J.card) else 0) =
   1/((b:ℝ)*U.card.choose j):=by
 obtain ⟨v,hv⟩:=card_pos.mp (show 0<J.card by omega)
 rw[sum_eq_single_of_mem U hu,if_pos hs,hc]
 intro V hv' hne
 exact if_neg (fun h=> hne (L83_m39 hp hv' hu (h hv) (hs hv)))
def L83_m231 (b K M:ℕ) (P:Fam n) (J:Block n):ℝ:=
   if (J.card:ℝ)<3/2*L n then
    exp (d J.card*(log 2+powN n (-45/100))+log n/100*J.card)*
     (K*((b-1:ℕ).descFactorial J.card:ℝ))/(M:ℝ)^J.card
   else ∑ U∈P,if J⊆U then 1/((b:ℝ)*U.card.choose J.card) else 0
theorem L83_m232 (b K M:ℕ) (P:Fam n) (J:Block n):
  0≤L83_m231 b K M P J:=by
 unfold L83_m231
 split
 ·positivity
 ·apply sum_nonneg
  intro U _
  split <;> positivity
theorem L83_m233 {P:Fam n} {R:Block n} {c:ℕ} (hp:P∈shapes R K c r)
  (T:Block n) (j b:ℕ) (hj:2≤ j)
  (a:Block n→ℝ) (ha:∀ J:Block n,J.card=j→ a J =
   ∑ U∈P,if J⊆U then 1/((b:ℝ)*U.card.choose J.card) else 0):
  (∑ U∈P,∑ J∈(U∩T).powersetCard j,a J)≤K*(1/(b:ℝ)):=by
 obtain ⟨hd,_,hk,_⟩:=L83_m24 hp
 have hh (U) (hu:U∈P):(∑ J∈(U∩T).powersetCard j,a J)≤1/(b:ℝ):=by
  have he (J) (hJ:J∈(U∩T).powersetCard j):a J=1/((b:ℝ)*U.card.choose j):=by
   obtain ⟨hs,hc⟩:=mem_powersetCard.mp hJ
   rw[ha J hc,L83_m230 hd j hj hu (hs.trans inter_subset_left) hc]
  rw[sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard]
  refine (mul_le_mul_of_nonneg_right (cast_le.mpr (choose_le_choose j
   (card_le_card (show U∩T⊆U from inter_subset_left)))) (by positivity:
   0≤1/((b:ℝ)*U.card.choose j))).trans ?_
  by_cases hb:b=0
  ·simp [hb]
  by_cases h0:U.card.choose j=0
  ·simp only[h0,cast_zero,zero_mul]; positivity
  have h₁:(0:ℝ)< b:=cast_pos.mpr (Nat.pos_of_ne_zero hb)
  have h₂:(0:ℝ)<U.card.choose j:=cast_pos.mpr (Nat.pos_of_ne_zero h0)
  exact le_of_eq (by field_simp)
 simpa only [sum_const,nsmul_eq_mul,hk] using sum_le_sum hh
include hn h hm u in
theorem L83_m234 {P:Fam n} {R:Block n}
  (hp:P∈shapes R K (b-1) r) (T:Block n) :
  let a:=L83_m231 b K M P
  let V:=(univ:Fam n).filter fun J=>2≤J.card∧J⊆T∧∃ U∈P,J⊆U
  (∑ J∈V,a J)≤ powN n (3/100)+K:=by
 intro a V
 have ha':=L83_m232 b K M P
 refine (L83_m201 hp T a ha').trans ?_
 let I:=Icc 2 (b-1)
 have hb:(0:ℝ)< b:=cast_pos.mpr (L83_m64 hn h).1
 have hk:0≤(K:ℝ):=cast_nonneg _
 have hx:0≤ powN n (25/1000):=L83_m72 _ _
 have hh (j) (hj:j∈I):
   (∑ U∈P,∑ J∈(U∩T).powersetCard j,a J)≤ powN n (25/1000)+K*(1/(b:ℝ)):=by
  obtain ⟨hj,hc⟩:=mem_Icc.mp hj
  by_cases hl:(j:ℝ)<3/2*L n
  ·refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
   let w:=exp (d j*(log 2+powN n (-45/100))+log n/100*j)*
    (16*K*((b-1:ℕ).descFactorial j:ℝ))/(M:ℝ)^j
   refine (L83_m202 hp T a j w (by unfold w; positivity) ?_).trans
    (L83_m207 hn h hm u hj hc _ _ le_rfl (fun _=>Or.inl le_rfl)
     (fun hh=>False.elim (not_le.mpr hl hh)))
   intro J hJ
   unfold a L83_m231
   rw[hJ,if_pos hl]
   unfold w
   exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith:(K:ℝ)≤16*K) (cast_nonneg _))
    (exp_pos _).le) (by positivity)
  ·refine (L83_m233 hp T j b hj a ?_).trans (le_add_of_nonneg_left hx)
   intro J hJ
   unfold a L83_m231
   rw[if_neg (by rwa [hJ])]
 refine (sum_le_sum hh).trans ?_
 rw[sum_const,nsmul_eq_mul,mul_add]
 apply add_le_add
 ·refine (mul_le_mul_of_nonneg_right (L83_m208 hn h).2.2 hx).trans ?_
  rw[L83_m59 hn]
  exact L83_m15 hn (by norm_num)
 ·have h1:(I.card:ℝ)≤ b:=by
   unfold I
   apply cast_le.mpr
   rw[Nat.card_Icc]; omega
  exact (mul_le_mul_of_nonneg_right h1 (by positivity:0≤K*(1/(b:ℝ)))).trans_eq
   (by field_simp)
theorem L83_m235 {P Q:Fam n} (hp:disj P) (hq:disj Q) (t:ℝ):
  let Y:=L83_m40 P Q
  exp (Ipair P Q*t)=exp (∑ J∈Y,d J.card*t) ∧
  (∑ J∈Y with 3/2*L n≤(J.card:ℝ),(J.card:ℝ))≤ cores P Q:=by
 intro Y
 constructor
 ·simpa only [Y,zero_mul,add_zero,exp_sum,sub_add_cancel,add_comm (1:ℝ)] using L83_m42 hp hq t 0
 ·let f:=fun p:Block n × Block n=> p.1∩p.2
  let A:=(P×ˢQ).filter fun uv=>2≤(f uv).card
  have hf:=L83_m41 hp hq
  unfold Y L83_m40 cores
  rw[sum_filter,sum_image hf]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
   (filter_subset _ _) ?_)
  ·intro p _
   have hiff:3/2*L n≤((f p).card:ℝ)↔3*L n≤2*((p.1∩p.2).card:ℝ):=by
    unfold f; constructor <;> intro h <;> linarith
   simp only[hiff,f]
   exact le_rfl
  ·intro p _ _
   split <;> positivity
theorem L83_m236 {P Y:Fam n} (hd:disj Y) (s:ℝ)
  (hs:∀ U∈P,(U.card:ℝ)<2*s)
  (hr:∀ J∈Y,∃ U∈P,J⊆U):
  let G:=Y.filter fun J=> s≤(J.card:ℝ)
  ∃ (V:Fam n) (j:Block n→ℕ),V⊆P ∧
   (∀ U∈V,s≤(j U:ℝ)∧j U≤U.card) ∧
   (∀ F:ℕ→ℝ,(∑ U∈V,F (j U))=∑ J∈G,F J.card) ∧
   (∀ F:Block n→ℕ→ℝ,∀ g:Block n→ℝ,
    (∀ J∈G,∀ U∈P,J⊆U→ g J≤F U J.card) →
    (∑ J∈G,g J)≤∑ U∈V,F U (j U)):=by
 intro G
 have hh (J:Block n):∃ U,J∈Y→U∈P∧J⊆U:=by
  by_cases hj:J∈Y
  ·obtain ⟨U,hu⟩:=hr J hj
   exact ⟨U,fun _=> hu⟩
  ·exact ⟨∅,fun h'=>False.elim (hj h')⟩
 choose row hrow using hh
 have hi:Set.InjOn row (G:Set (Block n)):=by
  intro I hi J hj he
  by_contra hne
  obtain ⟨hi,h₁⟩:=mem_filter.mp hi
  obtain ⟨hj,h₂⟩:=mem_filter.mp hj
  have hsub:I∪J⊆row J:=union_subset_iff.mpr
   ⟨(hrow I hi).2.trans_eq he,(hrow J hj).2⟩
  have hc:=card_le_card hsub
  rw[card_union_of_disjoint (hd hi hj hne)] at hc
  have hc':(I.card:ℝ)+J.card≤(row J).card:=by exact_mod_cast hc
  linarith only[hc',hs _ (hrow J hj).1,h₁,h₂]
 let j:=fun U=> if ht:∃ J∈G,row J=U then (Classical.choose ht).card else 0
 have hj (J) (hJ:J∈G):j (row J)=J.card:=by
  have ht:∃ I∈G,row I=row J:=⟨J,hJ,rfl⟩
  unfold j
  rw[dif_pos ht]
  exact congrArg card (hi (Classical.choose_spec ht).1 hJ (Classical.choose_spec ht).2)
 refine ⟨G.image row,j,?_,?_,?_,?_⟩
 ·intro U hu
  obtain ⟨J,hJ,rfl⟩:=mem_image.mp hu
  exact (hrow J (mem_filter.mp hJ).1).1
 ·intro U hu
  obtain ⟨J,hJ,rfl⟩:=mem_image.mp hu
  rw[hj J hJ]
  exact ⟨(mem_filter.mp hJ).2,
   card_le_card (hrow J (mem_filter.mp hJ).1).2⟩
 ·intro F
  rw[sum_image hi]
  exact sum_congr rfl fun J hJ=> congrArg F (hj J hJ)
 ·intro F g hg
  rw[sum_image hi]
  apply sum_le_sum
  intro J hJ
  rw[hj J hJ]
  exact hg J hJ _ (hrow J (mem_filter.mp hJ).1).1
   (hrow J (mem_filter.mp hJ).1).2
include hn h u in
theorem L83_m237
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  {J U:Block n} (hj:2≤J.card) (hu:U∈P) (hs:J⊆U):
  let a:=L83_m231 b K M P
  let c:=b-1
  let j:=J.card
  let t:=log 2+powN n (-45/100)
  let g:=log K+log (c.descFactorial j)+d j*t-j*log M-log (a J)
  0< a J∧(¬ 3/2*L n≤(j:ℝ)→ g=-(log n/100)*j) ∧
   (3/2*L n≤(j:ℝ)→ g ≤
    log (U.card.choose j)+log K+log (c.descFactorial j) +
     d j*t-j*log M+log b):=by
 intro a c j t g
 obtain ⟨hk,_,hM,_⟩:=L83_m203 hn h u
 have hb:(0:ℝ)< b:=cast_pos.mpr (L83_m64 hn h).1
 have huv:=card_le_card hs
 have hh:0<(U.card.choose j:ℝ):=cast_pos.mpr (choose_pos huv)
 have hc:j≤ c:=huv.trans ((L83_m24 hp).2.2.2.1 U hu).2.2
 have hd:(0:ℝ)< c.descFactorial j:=(L83_m204 hc).1
 by_cases hl:(j:ℝ)<3/2*L n
 ·have he:a J=exp (d j*t+log n/100*j)*(K*(c.descFactorial j:ℝ))/(M:ℝ)^j:=
   by unfold a L83_m231; exact if_pos hl
  refine ⟨by rw[he]; positivity,fun _=>?_,fun h=>False.elim (not_le.mpr hl h)⟩
  unfold g
  rw[he,log_div (by positivity) (by positivity),log_mul (exp_pos _).ne'
   (by positivity),log_exp,log_mul hk.ne' hd.ne',log_pow]
  ring
 ·have he:a J=1/((b:ℝ)*U.card.choose j):=
   by unfold a L83_m231; rw[if_neg hl]; exact L83_m230 (L83_m24 hp).1 j hj hu hs rfl b
  refine ⟨by rw[he]; positivity,fun h=>False.elim (hl (lt_of_not_ge h)),fun _=>?_⟩
  unfold g
  rw[he,one_div,log_inv,log_mul hb.ne' hh.ne']
  exact le_of_eq (by ring)
include hn h u in
theorem L83_m238
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r)
  {Y:Fam n} (hd:disj Y)
  (hY:∀ J∈Y,2≤J.card∧∃ U∈P,J⊆U):
  let a:=L83_m231 b K M P
  let c:=b-1
  let t:=log 2+powN n (-45/100)
  let g:=fun J:Block n=>
   log K+log (c.descFactorial J.card)+d J.card*t -
    J.card*log M-log (a J)
  let Z:=∑ J∈Y with 3/2*L n≤(J.card:ℝ),(J.card:ℝ)
  (∀ J∈Y,0< a J) ∧
  ∃ (V:Fam n) (j:Block n→ℕ),V⊆P ∧
  (∀ U∈V,3/2*L n≤(j U:ℝ)∧j U≤U.card) ∧
  (∑ U∈V,(j U:ℝ))=Z ∧
  (∑ J∈Y,g J)≤K*log b-log n/100*((unionV Y).card-Z) +
   ∑ U∈V,(log (U.card.choose (j U))+log K +
    log (c.descFactorial (j U))+d (j U)*t-j U*log M):=by
 intro a c t g Z
 have h0 (J) (hJ:J∈Y):0< a J ∧
   (¬ 3/2*L n≤(J.card:ℝ)→ g J=-(log n/100)*J.card):=by
  obtain ⟨h₂,U,hu,hs⟩:=hY J hJ
  have hh:=L83_m237 hn h u hp h₂ hu hs
  exact ⟨hh.1,hh.2.1⟩
 refine ⟨fun J hJ=>(h0 J hJ).1,?_⟩
 have hsize (U) (hu:U∈P):(U.card:ℝ)<2*(3/2*L n):=by
  have h1:(U.card:ℝ)≤((b-1:ℕ):ℝ):=
   cast_le.mpr ((L83_m24 hp).2.2.2.1 U hu).2.2
  linarith only[h1,(L83_m64 hn h).2.1,(L83_m51 hn).1]
 obtain ⟨V,j,hv,hj,hZ,hF⟩:=L83_m236 hd _ hsize (fun J hJ=>(hY J hJ).2)
 refine ⟨V,j,hv,hj,hZ (fun m=>(m:ℝ)),?_⟩
 let F:=fun (U:Block n) (m:ℕ)=> log (U.card.choose m)+log K +
   log (c.descFactorial m)+d m*t-m*log M
 have h₁:=hF (fun U m=>F U m+log b) g (by
  intro J hJ U hu hs
  obtain ⟨hJ,hl⟩:=mem_filter.mp hJ
  exact (L83_m237 hn h u hp (hY J hJ).1 hu hs).2.2 hl)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
 have h₂:V.card*log b≤K*log b:=
  mul_le_mul_of_nonneg_right (cast_le.mpr ((card_le_card hv).trans_eq
   (L83_m24 hp).2.2.1)) (log_nonneg (by exact_mod_cast (L83_m64 hn h).1))
 let p:=fun J:Block n=>3/2*L n≤(J.card:ℝ)
 have h₃:=sum_filter_add_sum_filter_not Y p g
 have h₄:=sum_filter_add_sum_filter_not Y p (fun J=>(J.card:ℝ))
 have he:((unionV Y).card:ℝ)=∑ J∈Y,(J.card:ℝ):=by exact_mod_cast L83_m196 hd
 have h₅:(∑ J∈Y with ¬ p J,g J) =
   -(log n/100)*∑ J∈Y with ¬ p J,(J.card:ℝ):=by
  rw[mul_sum]
  apply sum_congr rfl
  intro J hJ
  obtain ⟨hJ,hp'⟩:=mem_filter.mp hJ
  exact (h0 J hJ).2 hp'
 change (∑ J∈Y,g J)≤K*log b-log n/100*((unionV Y).card-Z) +
  ∑ U∈V,F U (j U)
 change Z+_=_ at h₄
 rw[←h₃,h₅,he,←h₄]
 change (∑ J∈Y with p J,g J)≤(∑ U∈V,F U (j U))+V.card*log b at h₁
 linarith only[h₁,h₂]
theorem L83_m239 {j:ℕ} (hm:(0:ℝ)<M) (hj:j≤M):
  (M:ℝ)^j≤ exp M*M.descFactorial j:=by
 refine (L83_m110 hm hj).trans (mul_le_mul_of_nonneg_right
  (exp_le_exp.mpr ?_) (cast_nonneg _))
 have h1:(j:ℝ)≤M:=cast_le.mpr hj
 have h2:0≤(M:ℝ)-j:=sub_nonneg.mpr h1
 have h3:((M:ℝ)-j)/M≤1:=
  (div_le_one hm).mpr (sub_le_self _ (cast_nonneg _))
 exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h2
  (log_nonpos (div_nonneg h2 hm.le) h3))).trans h1
include hn h hm cat u in
theorem L83_m240
  {P V:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  (hv:V⊆P) (j:Block n→ℕ) (hj:∀ U∈V,3/2*L n≤(j U:ℝ)∧j U≤U.card)
  {Z:ℝ} (hz:(∑ U∈V,(j U:ℝ))=Z) {m:ℕ} (hm':m≤M)
  (h₁:(M:ℝ)/100000< m) (h₂:Z≤ m) (h₃:Z≤98/100*M):
  let A:=∑ U∈V,
   (log (U.card.choose (j U))+log K+log ((b-1:ℕ).descFactorial (j U)) +
    d (j U)*(log 2+powN n (-45/100))-j U*log M)
  ∃ l₀:ℝ,(M:ℝ)^m≤ exp l₀*M.descFactorial m ∧
   l₀+A-log n/100*((m:ℝ)-Z)≤-(2/10000000)*M:=by
 intro A
 have hM:=(L83_m203 hn h u).2.2.1
 have hl:1000000000≤ log n:=by
  linarith only[(L83_m50 hn).1,(L83_m50 hn).2.1]
 rcases le_total ((m:ℝ)-Z) ((M:ℝ)/200000) with hs|hs
 ·let v:=Z/M
  have he:(M:ℝ)*v=Z:=by unfold v; field_simp
  have hv':v*M=Z:=(mul_comm _ _).trans he
  have hl':1/200000≤ v:=(le_div_iff₀ hM).mpr (by linarith)
  have hu:v≤98/100:=(div_le_iff₀ hM).mpr h₃
  have h4:=L83_m136 hn h hm cat u hp hr hv j hj v (hz.trans he.symm) hl' hu
  refine ⟨_,L83_m114 (v:=v) hM (by linarith:(m:ℝ)≤99/100*M)
   (hv'.le.trans h₂),?_⟩
  rw[hv']
  unfold A
  linarith only[h4,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h₂),h₂]
 ·have ha:A≤0:=by
   apply sum_nonpos
   intro U hu
   exact (L83_m206 hn h hm u (hj U hu).1 (hj U hu).2
    ((L83_m24 hp).2.2.2.1 U (hv hu)).2.2).1
  refine ⟨M,L83_m239 hM hm',?_⟩
  linarith only[mul_le_mul hl hs (by positivity) (by linarith),ha,hM]
theorem L83_m241 {Y:Fam n} (hd:disj Y) (hm:(0:ℝ)<M)
  (a C F:Block n→ℝ) {l₀ D μ W:ℝ} (hμ:0≤μ) (hw:0≤W)
  (ha:∀ J∈Y,0< a J) (hc:∀ J∈Y,0<C J)
  (hf:(M:ℝ)^(unionV Y).card≤ exp l₀*M.descFactorial (unionV Y).card)
  (hh:(M.descFactorial (unionV Y).card:ℝ)*μ≤(∏ J∈Y,C J)*W)
  (hl:l₀+(∑ J∈Y,(log (C J)+F J-J.card*log M-log (a J)))≤D):
  exp (∑ J∈Y,F J)*μ≤(∏ J∈Y,a J)*(exp D*W):=by
 let g:=fun J:Block n=> log (C J)+F J-J.card*log M-log (a J)
 have h1 (J) (hj:J∈Y):
   exp (F J)*C J=exp (g J)*a J*(M:ℝ)^J.card:=by
  unfold g
  rw[exp_sub,exp_sub,exp_add,exp_log (ha J hj),
   exp_log (hc J hj),exp_nat_mul,exp_log hm]
  have hp:=ha J hj
  field_simp
 have h2:=prod_congr rfl h1
 rw[prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,
  ←exp_sum,←exp_sum,prod_pow_eq_pow_sum,←L83_m196 hd] at h2
 let m:=(unionV Y).card
 let A:=∏ J∈Y,a J
 let B:=∏ J∈Y,C J
 let E:=exp (∑ J∈Y,F J)
 have h₀:0<E:=exp_pos _
 have h₁:0<A:=prod_pos ha
 apply le_of_mul_le_mul_right _ (pow_pos hm m)
 calc
  _≤E*μ*(exp l₀*M.descFactorial m):=
   mul_le_mul_of_nonneg_left hf (mul_nonneg h₀.le hμ)
  _=exp l₀*E*((M.descFactorial m:ℝ)*μ):=by ac_rfl
  _≤ exp l₀*E*(B*W):=mul_le_mul_of_nonneg_left hh (by positivity)
  _=exp l₀*(E*B)*W:=by ac_rfl
  _=A*(exp (l₀+∑ J∈Y,g J)*W)*(M:ℝ)^m:=by
   change E*B=exp (∑ J∈Y,g J)*A*(M:ℝ)^m at h2
   rw[h2,exp_add]; ac_rfl
  _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hl) hw) h₁.le) (pow_pos hm m).le
include hn h u in
theorem L83_m242:
  powN n (3/100)+K+(-(2/10000000)*M+K*log b)≤-(M:ℝ)/10000000:=by
 have h1:=(L83_m131 hn h u).2.2.1
 have h2:=(L83_m131 hn h u).2.2.2.1
 have h3:=(L83_m54 hn h).2.2.2.1
 rw[log_mul (by positivity) (by linarith only[(L83_m51 hn).1]:L n≠0)] at h3
 have h4:log b≤1+log (L n):=by linarith only[h3,log_two_lt_d9]
 have h7:1000000000*powN n (3/100)≤ powN n 1:=
  L83_m74 hn (by norm_num) (by norm_num)
 rw[show powN n 1=n from rpow_one _] at h7
 have hM:=L83_m68 u
 linarith only[h1,h2,mul_le_mul_of_nonneg_left h4 (cast_nonneg (α:=ℝ) K),
  h7,hM,cast_nonneg (α:=ℝ) M]
include hn h hm cat u in
theorem L83_m243
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  {T:Block n} (ht:T.card=M)
  {Y:Fam n} (hd:disj Y) (hs:unionV Y⊆T)
  (hY:∀ J∈Y,2≤J.card∧∃ U∈P,J⊆U)
  (hl:(M:ℝ)/100000<(unionV Y).card)
  (hu:(∑ J∈Y with 3/2*L n≤(J.card:ℝ),(J.card:ℝ))≤98/100*M):
  let a:=L83_m231 b K M P
  let c:=b-1
  let A:=shapes T K c r
  let t:=log 2+powN n (-45/100)
  let μ:=∑ Q∈A,if ∀ I∈Y,∃ U∈Q,I⊆U then (1:ℝ) else 0
  exp (∑ J∈Y,d J.card*t)*μ ≤
   (∏ J∈Y,a J)*(exp (-(2/10000000)*M+K*log b)*A.card):=by
 intro a c A t μ
 let Z:=∑ J∈Y with 3/2*L n≤(J.card:ℝ),(J.card:ℝ)
 let C:=fun J:Block n=>(K:ℝ)*(c.descFactorial J.card:ℝ)
 obtain ⟨hk,_,hM,_⟩:=L83_m203 hn h u
 have hc (J) (hJ:J∈Y):0<(c.descFactorial J.card:ℝ):=by
  obtain ⟨_,U,hu,hj⟩:=hY J hJ
  exact (L83_m204 ((card_le_card hj).trans ((L83_m24 hp).2.2.2.1 U hu).2.2)).1
 have hC (J) (hJ:J∈Y):0<C J:=mul_pos hk (hc J hJ)
 have he:(unionV Y).card≤M:=(card_le_card hs).trans_eq ht
 have hz:Z≤(unionV Y).card:=by
  rw[L83_m196 hd,cast_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
   (fun J _ _=> cast_nonneg _)
 obtain ⟨ha',V,j,hv,hj,hZ,hg⟩:=L83_m238 hn h u hp hd hY
 obtain ⟨l,hf,h₁⟩:=L83_m240 hn h hm cat u hp hr hv j hj hZ he hl hz hu
 have hμ:0≤μ:=by
  apply sum_nonneg
  intro Q _
  split <;> norm_num
 refine L83_m241 hd hM a C (fun J=> d J.card*t) hμ (cast_nonneg _) ha' hC hf
  (L83_m190 ht K r hd hs) ?_
 have hlog (J) (hJ:J∈Y):
   log (C J)+d J.card*t-J.card*log M-log (a J) =
    log K+log (c.descFactorial J.card)+d J.card*t -
     J.card*log M-log (a J):=by
  rw[show log (C J)=_ from log_mul hk.ne' (hc J hJ).ne']
 rw[sum_congr rfl hlog]
 unfold c t
 linarith only[hg,h₁]
theorem L83_m244 (S A:Finset (Fam n)) (hs:S⊆A) (V:Fam n)
  (cells:Fam n→Fam n) (f a:Block n→ℝ) (ha:∀ J,0≤ a J)
  (F:Fam n→ℝ) (D:ℝ)
  (hv:∀ Q∈S,cells Q⊆V)
  (he:∀ Q∈S,F Q=exp (∑ J∈cells Q,f J))
  (hf:∀ Q∈S,∀ J∈cells Q,∃ U∈Q,J⊆U)
  (hb:∀ Q∈S,
   let Y:=cells Q
   let μ:=∑ Q'∈A,if ∀ I∈Y,∃ U∈Q',I⊆U then (1:ℝ) else 0
   exp (∑ J∈Y,f J)*μ≤(∏ J∈Y,a J)*(exp D*A.card)):
  (∑ Q∈S,F Q)≤ exp ((∑ J∈V,a J)+D)*A.card:=by
 have hV (Q) (hq:Q∈S):cells Q∈V.powerset:=mem_powerset.mpr (hv Q hq)
 rw[←sum_fiberwise_of_maps_to (g:=cells) hV]
 let W:=exp D*A.card
 have hw:0≤W:=by unfold W; positivity
 calc
  _≤∑ Y∈V.powerset,(∏ J∈Y,a J)*W:=by
   apply sum_le_sum
   intro Y _
   by_cases ht:(S.filter fun Q=> cells Q=Y).Nonempty
   ·obtain ⟨Q,hq⟩:=ht
    obtain ⟨hQ,rfl⟩:=mem_filter.mp hq
    let Y:=cells Q
    let B:=S.filter fun R=> cells R=Y
    let g:=fun R:Fam n=> if ∀ I∈Y,∃ U∈R,I⊆U then (1:ℝ) else 0
    have hsub:B⊆A:=(filter_subset _ _).trans hs
    have h' (R) (hr:R∈B):F R=exp (∑ J∈Y,f J)*g R:=by
     obtain ⟨hr,hY⟩:=mem_filter.mp hr
     have h1:∀ I∈Y,∃ U∈R,I⊆U:=by rw[←hY]; exact hf R hr
     unfold g
     rw[he R hr,hY,if_pos h1,mul_one]
    rw[sum_congr rfl h',←mul_sum]
    refine le_trans ?_ (hb Q hQ)
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
     (fun R _ _=> by unfold g; split <;> norm_num)) (exp_pos _).le
   ·rw[not_nonempty_iff_eq_empty.mp ht,sum_empty]
    exact mul_nonneg (prod_nonneg (fun J _=> ha J)) hw
  _≤_:=by
   rw[←sum_mul,←prod_one_add,exp_add,mul_assoc]
   apply mul_le_mul_of_nonneg_right _ hw
   rw[exp_sum]
   exact Finset.prod_le_prod (fun J _=> add_nonneg zero_le_one (ha J))
    (fun J _=> by linarith only[add_one_le_exp (a J)])
include hn h hm cat u in
theorem L83_m245
  {P:Fam n} {R:Block n} (hp:P∈shapes R K (b-1) r) (hr:R.card=M)
  {T:Block n} (ht:T.card=M)
  (S:Finset (Fam n)) (hs:S⊆shapes T K (b-1) r)
  (hsz:∀ Q∈S,(M:ℝ)/100000<L83_m33 P Q)
  (hu:∀ Q∈S,cores P Q≤98/100*M):
  (∑ Q∈S,exp (Ipair P Q*(log 2+powN n (-45/100)))) ≤
   exp (-(M:ℝ)/10000000)*(shapes T K (b-1) r).card:=by
 let A:=shapes T K (b-1) r
 let V:=(univ:Fam n).filter fun J=>2≤J.card∧J⊆T∧∃ U∈P,J⊆U
 let Y:=L83_m40 P
 let t:=log 2+powN n (-45/100)
 let a:=L83_m231 b K M P
 let D:=-(2/10000000)*M+K*log b
 have ha:=L83_m232 b K M P
 have had:disj P:=(L83_m24 hp).1
 have hqd (Q:Fam n) (hq:Q∈S):disj Q:=(L83_m24 (hs hq)).1
 have hj (Q:Fam n) (hq:Q∈S) (J:Block n) (hJ:J∈Y Q):
   2≤J.card∧(∃ U∈P,J⊆U)∧(∃ U∈Q,J⊆U):=
  (L83_m195 had (hqd Q hq)).2.1 J hJ
 have hsub (Q:Fam n) (hq:Q∈S) (J:Block n) (hJ:J∈Y Q):J⊆T:=by
  obtain ⟨U,hU,hJU⟩:=(hj Q hq J hJ).2.2
  exact hJU.trans ((L83_m24 (hs hq)).2.2.2.1 U hU).1
 refine (L83_m244 S A hs V Y (fun J=> d J.card*t) a ha
  (fun Q=> exp (Ipair P Q*t)) D ?_ ?_ ?_ ?_).trans ?_
 ·intro Q hq J hJ
  exact mem_filter.mpr ⟨mem_univ _,(hj Q hq J hJ).1,hsub Q hq J hJ,
   (hj Q hq J hJ).2.1⟩
 ·intro Q hq
  exact (L83_m235 had (hqd Q hq) t).1
 ·exact fun Q hq J hJ=>(hj Q hq J hJ).2.2
 ·intro Q hq
  have hT:unionV (Y Q)⊆T:=by
   intro v hv
   obtain ⟨J,hJ,hv⟩:=mem_biUnion.mp hv
   exact hsub Q hq J hJ hv
  have hY:=L83_m195 had (hqd Q hq)
  exact L83_m243 hn h hm cat u hp hr ht hY.1 hT
   (fun J hJ=>⟨(hj Q hq J hJ).1,(hj Q hq J hJ).2.1⟩)
   ((hsz Q hq).trans_eq hY.2.2.symm)
   ((L83_m235 had (hqd Q hq) t).2.trans (hu Q hq))
 ·have h1:(∑ J∈V,a J)≤ powN n (3/100)+K:=
   L83_m234 hn h hm u hp T
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
   ((add_le_add h1 (le_refl D)).trans (L83_m242 hn h u))) (cast_nonneg _)
end
open Real Finset in
theorem L83 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (cat : Catalog n)
    (u : Batch n b k y H M K r) (ha : Normal b H M K r) :
    (denseTrial b k y H M K r).FarSum := by
 apply L83_m5 ha
 ·intro R hR
  rw[←hR]
  exact L83_m25 _ _ _ _
 intro T0 i hi X hX
 let R:=leftV i.1
 let T:=leftV X
 let c:=b-1
 let a:=edgesIn c r/d M
 let q:=if y≤46/100 then (r c:ℝ)/nu M c else 0
 let l:=(R∩T).card
 let D:=a^2*d l+q^2*nu l c
 let A:=a*((inside i.2∩pairs T).card:ℝ)+q*countIn c i.2 T
 let B:=fun Q:Fam n=> a*((inside Q∩pairs R).card:ℝ)+q*countIn c Q R
 let g:=fun Q=>Ipair i.2 Q*(log 2+powN n (-45/100))
 let small:=fun Q:Fam n=>
  (L83_m33 i.2 Q)≤ powN n (23/100)
 let far:=fun Q:Fam n=>¬ 98/100*(M:ℝ)< cores i.2 Q
 let S:=(shapes T K c r).filter (admB b H)
 let W:=∑ Q∈shapes T K c r,partWeight b H Q
 let s:=powN n (-1/100)
 have ha':0≤ a:=div_nonneg
  (sum_nonneg fun j _=> mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  (Nat.cast_nonneg _)
 have hq:0≤ q:=by
  unfold q
  split
  ·unfold nu
   positivity
  ·exact le_rfl
 have hB (Q:Fam n) (_h:Q∈S):0≤B Q:=by
  unfold B countIn num
  positivity
 have hA:0≤A:=by
  unfold A countIn num
  positivity
 have hW:0≤W:=sum_nonneg (fun Q _=>L83_m2 b H Q)
 obtain ⟨hs,he⟩:=(L83_m16 hn).2
 have hi':i.1∈retained b k y H M K:=(mem_filter.mp hi).2.1
 have hp:i.2∈shapes R K c r:=(mem_filter.mp hi).2.2.1
 have had:admB b H i.2:=(mem_filter.mp hi).2.2.2
 have hr:=(mem_filter.mp hi').2.1
 have ht:=(mem_filter.mp hX).2.1
 have hd:=L83_m24 hp
 have hsh (Q:Fam n) (hQ:Q∈S):Q∈shapes T K c r:=(mem_filter.mp hQ).1
 have hQ (Q:Fam n) (hQ:Q∈S):disj Q:=(L83_m24 (hsh Q hQ)).1
 let t:=log 2+powN n (-45/100)
 refine le_trans (le_of_eq ?_) (L83_m20 S (partWeight b H) g B small far A D s W
  (fun Q _=>L83_m2 b H Q) hB hW hA hs he ?_ ?_ ?_)
 ·apply sum_congr rfl
  intro Q _
  by_cases hf:far Q
  ·rw[if_pos (show ¬ T0.near i (X,Q) from hf),if_pos hf]
   apply congrArg (fun x:ℝ=> partWeight b H Q*x)
   change exp (g Q+(-edgesIn c r/d M)^2*d l+q^2*nu l c +
    (-edgesIn c r/d M)*(((inside i.2∩pairs T).card:ℝ) +
     (inside Q∩pairs R).card)-q*(countIn c i.2 T+countIn c Q R)) =
    exp (g Q+D-A-B Q)
   apply congrArg exp
   unfold A B D a
   ring
  ·rw[if_neg (show ¬ ¬ T0.near i (X,Q) from hf),if_neg hf]
 ·exact L83_m62 hd.1 (S.filter small) (fun Q h=> hQ Q (mem_filter.mp h).1)
   (partWeight b H) t A s W (by positivity) (L83_m229 hn h hm u ht hp had _
    (fun Q h=> hsh Q (mem_filter.mp h).1) (fun _ h=>(mem_filter.mp h).2))
 ·exact L83_m46 ha hX hd.1 (fun U hU=>(hd.2.2.2.1 U hU).2.2)
   (L83_m61 hn h) B D (L83_m88 hn h hm u R hX _ _ (Nat.cast_nonneg _)
    (L83_m108 hn h hm u R T ht))
 let E:=S.filter fun Q=>¬ small Q∧far Q
 let medium:=fun Q:Fam n=>L83_m33 i.2 Q≤(M:ℝ)/100000
 have hh (Q) (h:Q∈E):=mem_filter.mp h
 have hs' (Q) (h:Q∈E):=hsh Q (hh Q h).1
 have hmid:=L83_m63 hd.1 (E.filter medium)
  (fun Q h=>(L83_m24 (hs' Q (mem_filter.mp h).1)).1)
  (partWeight b H) (fun Q _=>L83_m2 b H Q) t D s W (1/100000) (powN n (23/100))
  (powN n (1/5)) hW (by positivity) (rpow_nonneg (Nat.cast_nonneg _) _)
  (fun Q h=>(lt_of_not_ge (hh Q (mem_filter.mp h).1).2.1).le)
  (L83_m82 hn h hm u R hX) (L83_m211 hn h hm u ht hp _
   (fun Q h=> hs' Q (mem_filter.mp h).1) (fun _ h=>(mem_filter.mp h).2))
 suffices hh':(∑ Q∈E,partWeight b H Q*exp (Ipair i.2 Q*t+D))≤2*s*W by
  refine le_trans (le_of_eq (sum_congr ?_ ?_)) hh'
  ·ext Q
   simp only[E,mem_filter]
  ·intros
   rfl
 rw[←sum_filter_add_sum_filter_not E medium,two_mul,add_mul]
 refine add_le_add hmid (L83_m148 hn h hm u ha R i.2 hX _ ?_
  (L83_m245 hn h hm cat u hp hr ht _ ?_ ?_ ?_))
 ·exact fun Q h=>(mem_filter.mp (hh Q (mem_filter.mp h).1).1).2
 ·exact fun Q h=> hs' Q (mem_filter.mp h).1
 ·exact fun _ h=> lt_of_not_ge (mem_filter.mp h).2
 ·exact fun Q h=> le_of_not_gt (hh Q (mem_filter.mp h).1).2.2
theorem L84_aux1_pk056 {D : Fam n} {v : Fin n} :
    v ∈ unionV D ↔ ∃ U ∈ D, v ∈ U :=
  Finset.mem_biUnion
theorem L84_aux2_pk056 {D : Fam n} (hd : disj D) {U V : Block n} (hu : U ∈ D) (hv : V ∈ D)
    {x : Fin n} (hx : x ∈ U) (hy : x ∈ V) : U = V := by
  by_contra h
  exact Finset.disjoint_left.mp (hd hu hv h) hx hy
theorem L84_aux3_pk056 {D : Fam n} (hd : disj D) :
    (unionV D).card = ∑ U ∈ D, U.card :=
  Finset.card_biUnion (t := id) hd
theorem L84_aux4_pk056 {D : Fam n} (he : (fibers b H).Nonempty)
    (hd : D ∈ retained b k y H M K) :
    disj D ∧ D ⊆ available b H ∧ D.card + K = k ∧ (leftV D).card = M ∧
    goodPack b H D ∧
    ∀ U ∈ D, b ≤ U.card ∧ U.card ≤ b+1 ∧ U.powersetCard b ⊆ H := by
  obtain ⟨hc,hl,hk⟩ := Finset.mem_filter.mp hd
  obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hc
  obtain ⟨ha,hdis,_⟩ := Finset.mem_filter.mp hp
  have hs := Finset.mem_powerset.mp ha
  refine ⟨hdis,hs,hk,hl,hg,?_⟩
  intro U hu
  rcases Finset.mem_union.mp (hs hu) with hm | hm
  · obtain ⟨G,hG⟩ := he
    simp only [fibers, fiber, Finset.mem_filter] at hG
    have hh : family b G = H := hG.2
    have hbu : U.card = b := (Finset.mem_filter.mp (hh.symm ▸ hm : U ∈ family b G)).2.1
    refine ⟨by omega,by omega,?_⟩
    intro V hv
    obtain ⟨hv,hc⟩ := Finset.mem_powersetCard.mp hv
    have hEq := Finset.eq_of_subset_of_card_le hv (by omega)
    rwa [hEq]
  · obtain ⟨_,hu',hs'⟩ := Finset.mem_filter.mp hm
    exact ⟨by omega,by omega,hs'⟩
theorem L84_aux5_pk056 (hb : 2 ≤ b) {D : Fam n} (hd : disj D) {U : Block n}
    (hl : b ≤ U.card) (hh : U.card ≤ b+1) (hs : U.powersetCard b ⊆ H)
    (hn : ∀ V ∈ D, ¬ U ⊆ V) :
    ∃ W ∈ H, W ⊆ U ∧ W.card = b ∧ ∀ V ∈ D, ¬ W ⊆ V := by
  obtain ⟨W,hw⟩ := Finset.powersetCard_nonempty.mpr hl
  obtain ⟨hsw,hc⟩ := Finset.mem_powersetCard.mp hw
  by_cases ht : ∀ V ∈ D, ¬ W ⊆ V
  · exact ⟨W,hs hw,hsw,hc,ht⟩
  push Not at ht
  obtain ⟨V,hv,hwv⟩ := ht
  obtain ⟨x,hx,hxv⟩ := Finset.not_subset.mp (hn V hv)
  have he : U.card = b+1 := by
    by_contra h
    have heq := Finset.eq_of_subset_of_card_le hsw (by omega)
    exact hxv (hwv (heq.symm ▸ hx))
  obtain ⟨w,hw'⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  have h1 : (U.erase w).card = b := by
    rw [Finset.card_erase_of_mem (hsw hw')]
    omega
  have h2 : U.erase w ⊆ U := fun _ hm => (Finset.mem_erase.mp hm).2
  refine ⟨U.erase w,hs (Finset.mem_powersetCard.mpr ⟨h2,h1⟩),h2,h1,?_⟩
  intro V' hv' he'
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (W.erase w).card by
    rw [Finset.card_erase_of_mem hw']
    omega)
  obtain ⟨hzw,hz⟩ := Finset.mem_erase.mp hz
  have heq := L84_aux2_pk056 hd hv hv' (hwv hz) (he' (Finset.mem_erase.mpr ⟨hzw,hsw hz⟩))
  subst V'
  apply hxv
  exact he' (Finset.mem_erase.mpr ⟨fun hxw => hxv (hxw.symm ▸ hwv hw'),hx⟩)
theorem L84_aux6_pk056 {E : Fam n} (he : disj E) {S : Fam n} (hS : S ⊆ E)
    {R T : Block n} (ht : ∀ U ∈ E, ∀ x ∈ U, x ∉ T) :
    (∑ U ∈ S, (U ∩ R).card) ≤ (R \ T).card := by
  have hd : (S : Set (Block n)).PairwiseDisjoint (fun U => U ∩ R) := by
    intro U hu V hv hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (L84_aux2_pk056 he (hS hu) (hS hv) (Finset.mem_inter.mp hx).1
      (Finset.mem_inter.mp hy).1)
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  apply Finset.biUnion_subset.mpr
  intro U hu x hx
  obtain ⟨hx,hr⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_sdiff.mpr ⟨hr,ht U (hS hu) x hx⟩
theorem L84_aux7_pk056 (hb : 2 ≤ b) {D E : Fam n} (hd : disj D) (he : disj E)
    (hg : goodPack b H D)
    (hc : ∀ U ∈ E, b ≤ U.card ∧ U.card ≤ b+1 ∧ U.powersetCard b ⊆ H)
    {S : Fam n} (hs : S ⊆ E) (hno : ∀ U ∈ S, ∀ V ∈ D, ¬ U ⊆ V) :
    (32:ℝ)*b*(S.card - powN n (6/100)) ≤
      100*((leftV D \ leftV E).card : ℝ) := by
  have hx : ∀ U ∈ S, ∃ W ∈ H, W ⊆ U ∧ W.card = b ∧ ∀ V ∈ D, ¬ W ⊆ V := by
    intro U hu
    obtain ⟨hl,hh,hs'⟩ := hc U (hs hu)
    exact L84_aux5_pk056 hb hd hl hh hs' (hno U hu)
  choose! f hf using hx
  let p := fun U : Block n => 68*b ≤ 100*(f U \ leftV D).card
  have hexc : ((S.filter p).card : ℝ) ≤ powN n (6/100) := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn f ?_ ?_)) hg.2
    · intro U hu
      obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hu
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨(hf U hu).1,hp,(hf U hu).2.2.2⟩
    · intro U hu V hv heq
      have hu' := (Finset.mem_filter.mp hu).1
      have hv' := (Finset.mem_filter.mp hv).1
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (f U).card by
        rw [(hf U hu').2.2.1]
        omega)
      exact L84_aux2_pk056 he (hs hu') (hs hv') ((hf U hu').2.1 hx)
        ((hf V hv').2.1 (heq ▸ hx))
  let B := S.filter (fun U => ¬ p U)
  have hout : (∑ U ∈ B, (U ∩ leftV D).card) ≤ (leftV D \ leftV E).card := by
    refine L84_aux6_pk056 he (fun _ hu => hs (Finset.mem_filter.mp hu).1) ?_
    intro U hu x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (L84_aux1_pk056.mpr ⟨U,hu,hx⟩)
  have hcount : B.card * (32*b) ≤ 100*(leftV D \ leftV E).card := by
    refine le_trans ?_ (Nat.mul_le_mul_left 100 hout)
    rw [Finset.mul_sum]
    calc
      _ = ∑ _U ∈ B, 32*b := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro U hu
        obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hu
        have hl : (f U ∩ leftV D).card ≤ (U ∩ leftV D).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨(hf U hu).2.1 hx,hx'⟩
        have hsum := Finset.card_sdiff_add_card_inter (f U) (leftV D)
        have hsize := (hf U hu).2.2.1
        unfold p at hp
        omega
  have hsplit : ((S.filter p).card : ℝ) + B.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) p
  have hreal : (B.card : ℝ) * (32*b) ≤ 100*((leftV D \ leftV E).card : ℝ) := by
    exact_mod_cast hcount
  have hle : (S.card : ℝ) - powN n (6/100) ≤ B.card := by linarith only [hsplit,hexc]
  rw [mul_comm (32 * (b : ℝ))]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hreal
theorem L84_aux8_pk056 {D : Fam n} (hd : disj D)
    (hc : ∀ U ∈ D, b ≤ U.card ∧ U.card ≤ b+1 ∧ U.powersetCard b ⊆ H) :
    (unionV D).card = D.card*b + (D.filter fun U => U.card = b+1).card := by
  rw [L84_aux3_pk056 hd]
  calc
    _ = ∑ U ∈ D, (b + if U.card = b+1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro U hu
      obtain ⟨hl,hh,_⟩ := hc U hu
      split <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
theorem L84_aux9_pk056 (hb : 2 ≤ b) {D E : Fam n} (hd : disj D) (he : disj E)
    (hD : ∀ U ∈ D, b ≤ U.card ∧ U.card ≤ b+1 ∧ U.powersetCard b ⊆ H)
    (hE : ∀ U ∈ E, b ≤ U.card ∧ U.card ≤ b+1 ∧ U.powersetCard b ⊆ H)
    (hk : D.card = E.card) (hm : (leftV D).card = (leftV E).card) :
    (E \ D).card ≤ 2 * ((E \ D).filter fun U => ∀ V ∈ D, ¬ U ⊆ V).card := by
  let p := fun U : Block n => ∀ V ∈ D, ¬ U ⊆ V
  let F := D.filter fun U => U.card = b+1
  let G := E.filter fun U => U.card = b+1
  have heq : F.card = G.card := by
    have hd' := L84_aux8_pk056 hd hD
    have he' := L84_aux8_pk056 he hE
    have hl := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unionV D))
    have hr := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unionV E))
    unfold leftV at hm
    rw [hk] at hd'
    unfold F G
    omega
  have hsub : G \ F ⊆ (E \ D).filter p := by
    intro U hu
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hu
    have hn' : U ∉ D := fun h => hn (Finset.mem_filter.mpr ⟨h,hc⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hn'⟩,?_⟩
    intro V hv h
    have eq := Finset.eq_of_subset_of_card_le h (hc.symm ▸ (hD V hv).2.1)
    exact hn' (eq.symm ▸ hv)
  let B := (E \ D).filter fun U => ¬ p U
  have hex : ∀ U ∈ B, ∃ V ∈ F \ G, U ⊆ V := by
    intro U hu
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
    unfold p at hp
    push Not at hp
    obtain ⟨V,hv,h⟩ := hp
    have hneq : U ≠ V := fun hh => hn (hh.symm ▸ hv)
    have hlt : ¬ V.card ≤ U.card := fun heq => hneq (Finset.eq_of_subset_of_card_le h heq)
    have hl := (hE U hu).1
    have hr := (hD V hv).2.1
    refine ⟨V, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hv,by omega⟩,?_⟩,h⟩
    intro hv'
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact hneq (L84_aux2_pk056 he hu (Finset.mem_filter.mp hv').1 hx (h hx))
  choose! f hf using hex
  have hi : B.card ≤ (F \ G).card := by
    apply Finset.card_le_card_of_injOn f (fun U hu => (hf U hu).1)
    intro U hu V hv h
    have hu' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have hv' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    by_contra hne
    have hdj := Finset.disjoint_iff_inter_eq_empty.mp (he hu' hv' hne)
    have hs : U ∪ V ⊆ f V := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxu | hxv
      · rw [← h]
        exact (hf U hu).2 hxu
      · exact (hf V hv).2 hxv
    have hle := Finset.card_le_card hs
    have hadd := Finset.card_union_add_card_inter U V
    rw [Finset.card_eq_zero.mpr hdj] at hadd
    have hsz := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf V hv).1).1).2
    have h1 := (hE U hu').1
    have h2 := (hE V hv').1
    omega
  rw [Finset.card_sdiff_comm heq] at hi
  have hle := hi.trans (Finset.card_le_card hsub)
  have hcount : ((E \ D).filter p).card + B.card = (E \ D).card :=
    Finset.card_filter_add_card_filter_not p
  change (E \ D).card ≤ 2 * ((E \ D).filter p).card
  omega
theorem L84_aux10_pk056 {P Q : Fam n} (hp : disj P) (hq : disj Q) :
    cores P Q ≤ ((unionV P ∩ unionV Q).card : ℝ) := by
  let cell := fun uv : Block n × Block n => uv.1 ∩ uv.2
  have hd : (↑(P ×ˢ Q) : Set (Block n × Block n)).PairwiseDisjoint cell := by
    intro a ha b hb hne
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_inter.mp hy
    exact hne (Prod.ext (L84_aux2_pk056 hp ha₁ hb₁ h1 h3) (L84_aux2_pk056 hq ha₂ hb₂ h2 h4))
  have hs : (P ×ˢ Q).biUnion cell ⊆ unionV P ∩ unionV Q := by
    apply Finset.biUnion_subset.mpr
    intro a ha x hx
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨L84_aux1_pk056.mpr ⟨_,ha₁,hx₁⟩, L84_aux1_pk056.mpr ⟨_,ha₂,hx₂⟩⟩
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hs))
  rw [Finset.card_biUnion hd, Nat.cast_sum]
  unfold cores
  apply Finset.sum_le_sum
  intro a _
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _
theorem L84_aux11_pk056 (hb : 2 ≤ b) (u : Batch n b k y H M K r)
    {i j : Item n} (hi : i ∈ (denseTrial b k y H M K r).C)
    (hj : j ∈ (denseTrial b k y H M K r).C) :
    (i.1 \ j.1).card = (j.1 \ i.1).card ∧
    (32:ℝ)*b*(((j.1 \ i.1).card : ℝ) - 2*powN n (6/100)) ≤
      200*((M : ℝ) - cores i.2 j.2) := by
  change i ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hi
  change j ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hj
  obtain ⟨_,hi,hip,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hj,hjp,_⟩ := Finset.mem_filter.mp hj
  obtain ⟨hdi,_,hki,hmi,hgi,hci⟩ := L84_aux4_pk056 u.he hi
  obtain ⟨hdj,_,hkj,hmj,_,hcj⟩ := L84_aux4_pk056 u.he hj
  have hk : i.1.card = j.1.card := by omega
  refine ⟨Finset.card_sdiff_comm hk,?_⟩
  let S := (j.1 \ i.1).filter fun U => ∀ V ∈ i.1, ¬ U ⊆ V
  have hx : ((j.1 \ i.1).card : ℝ) ≤ 2*(S.card : ℝ) := by
    exact_mod_cast L84_aux9_pk056 hb hdi hdj hci hcj hk (hmi.trans hmj.symm)
  have he : (32:ℝ)*b*(S.card - powN n (6/100)) ≤
      100*((leftV i.1 \ leftV j.1).card : ℝ) := by
    refine L84_aux7_pk056 hb hdi hdj hgi hcj ?_ ?_
    · intro U hu
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    · intro U hu
      exact (Finset.mem_filter.mp hu).2
  simp only [shapes,bins,Finset.mem_filter] at hip hjp
  obtain ⟨_,hpi,hei,_⟩ := hip.1
  obtain ⟨_,hpj,hej,_⟩ := hjp.1
  have hcore := L84_aux10_pk056 hpi hpj
  rw [hei,hej] at hcore
  have heq : ((leftV i.1 \ leftV j.1).card : ℝ) +
      ((leftV i.1 ∩ leftV j.1).card : ℝ) = M := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter (leftV i.1) (leftV j.1)).trans hmi
  have hg := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 32*(b:ℝ))
  linarith only [hg,he,hcore,heq]
theorem L84_aux12_pk056 {α : Type} (s : Finset α) (h : ℝ) :
    (∑ U ∈ s.powerset, Real.exp ((U.card : ℝ)*(-h))) ≤
      Real.exp ((s.card : ℝ)*Real.exp (-h)) := by
  have ha := Finset.prod_one_add (f := fun _ : α => Real.exp (-h)) s
  simp only [Finset.prod_const, ← Real.exp_nat_mul] at ha
  rw [← ha, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm]
  exact Real.add_one_le_exp _
theorem L84_aux13_pk056 {α : Type} (s : Finset α) (m h : ℝ) (hh : 0 ≤ h) :
    (((s.powerset.filter fun U => (U.card : ℝ) ≤ m).card : ℝ)) ≤
      Real.exp (h*m+(s.card : ℝ)*Real.exp (-h)) := by
  let D := s.powerset.filter fun U => (U.card : ℝ) ≤ m
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(h*m)))
  rw [← Real.exp_add, show h*m+s.card*Real.exp (-h)+ -(h*m) =
      s.card*Real.exp (-h) by ring]
  refine le_trans ?_ (L84_aux12_pk056 s h)
  have hs : D ⊆ s.powerset := Finset.filter_subset _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => (Real.exp_pos _).le))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro U hu
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hu).2 hh]
theorem L84_aux14_pk056 {α : Type} [DecidableEq α] (s D : Finset α) (C : Finset (Finset α))
    (m h g : ℝ) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hc : ∀ E ∈ C, E ⊆ s ∧ ((E \ D).card : ℝ) ≤ m ∧ ((D \ E).card : ℝ) ≤ m) :
    (C.card : ℝ) ≤ Real.exp (h*m+(s.card : ℝ)*Real.exp (-h)+
      (g*m+(D.card : ℝ)*Real.exp (-g))) := by
  let A := s.powerset.filter fun U => (U.card : ℝ) ≤ m
  let B := D.powerset.filter fun U => (U.card : ℝ) ≤ m
  have hinj : C.card ≤ (A ×ˢ B).card := by
    apply Finset.card_le_card_of_injOn (fun E => (E \ D, D \ E))
    · intro E he
      obtain ⟨hs,ha,hb⟩ := hc E he
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (fun _ hx => hs (Finset.mem_sdiff.mp hx).1),ha⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,hb⟩⟩
    · intro E _ F _ heq
      have h1 : E \ D = F \ D := congrArg Prod.fst heq
      have h2 : D \ E = D \ F := congrArg Prod.snd heq
      apply Finset.ext
      intro x
      have he : x ∈ E \ D ↔ x ∈ F \ D := by rw [h1]
      have hf : x ∈ D \ E ↔ x ∈ D \ F := by rw [h2]
      simp only [Finset.mem_sdiff] at he hf
      tauto
  rw [Finset.card_product] at hinj
  refine le_trans (Nat.cast_le.mpr hinj) ?_
  rw [Nat.cast_mul,Real.exp_add]
  exact mul_le_mul (L84_aux13_pk056 s m h hh) (L84_aux13_pk056 D m g hg)
    (Nat.cast_nonneg _) (Real.exp_pos _).le
theorem L84_aux15_pk056 (u : Batch n b k y H M K r) (cat : Catalog n) :
    (∑ i ∈ Finset.Icc 1 (b-1), (r i : ℝ)*Real.exp (4*((M:ℝ)/K-i))) ≤
      K*Real.exp 12 + (L n)^4*Real.exp (40*Real.sqrt (L n)) := by
  let c := b-1
  let μ := (M:ℝ)/K
  let π := distSize c (zeta M K c)
  let w := fun i : ℕ => Real.exp (4*(μ-i))
  let Z := Real.exp (40*Real.sqrt (L n))
  have hp := cat M K c u.params
  have hz : Saddle M K c (zeta M K c) := Classical.epsilon_spec hp.1.exists
  have hz0 := hz.1
  have hn : ∀ i, 0 ≤ π i := by
    intro i
    have hw : ∀ j, 0 ≤ wt (zeta M K c) j := by
      intro j
      unfold wt
      positivity
    exact div_nonneg (hw _) (Finset.sum_nonneg (fun j _ => hw j))
  have hsg : (∑ i ∈ Finset.Icc 1 c, π i*w i) ≤ Real.exp 12 := by
    have h := hp.2.1 (-4)
    change (∑ i ∈ Finset.Icc 1 c, π i * Real.exp (-4*((i : ℝ) - μ))) ≤ _ at h
    have eq : ∀ i : ℕ, -4*((i : ℝ) - μ) = 4*(μ-i) := by intro i; ring
    simp only [eq,show (3:ℝ)*(-4)^2/4 = 12 by norm_num] at h
    exact h
  have hdiff : (∑ i ∈ Finset.Icc 1 c, |(r i:ℝ) - K*π i|) ≤ (L n)^4 :=
    u.prof.1.2.2.2.2
  have hwle : ∀ i ∈ Finset.Icc 1 c, (r i:ℝ)*w i ≤
      (K : ℝ)*(π i*w i) + |(r i:ℝ)-K*π i| * Z := by
    intro i hi
    have hwi := Real.exp_pos (4*(μ-i))
    change 0 < w i at hwi
    by_cases hr : 0 < r i
    · have hbound : |(i:ℝ)-μ| ≤ 10*Real.sqrt (L n) := u.prof.1.2.2.1 i hi hr
      have he : w i ≤ Z := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hbound).1])
      have hm := mul_le_mul (le_abs_self ((r i:ℝ)-K*π i)) he hwi.le (by positivity)
      linarith only [hm]
    · have h0 : r i = 0 := by omega
      rw [h0,Nat.cast_zero,zero_mul]
      have hπ := hn i
      unfold Z
      positivity
  have hsum := Finset.sum_le_sum hwle
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hsg (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le))
theorem L84_aux16_pk056 (u : Batch n b k y H M K r) (cat : Catalog n)
    {R : Block n} {Q V : Fam n} (hq : Q ∈ shapes R K (b-1) r) (hv : V ⊆ Q)
    (l : ℝ) :
    4*(∑ U ∈ V, ((M:ℝ)/K - U.card)) ≤ (l+14)*V.card +
      Real.exp (-l-15) * (K*Real.exp 12 + (L n)^4*Real.exp (40*Real.sqrt (L n))) := by
  let w := fun i : ℕ => Real.exp (4*((M:ℝ)/K-i))
  simp only [shapes,bins,Finset.mem_filter] at hq
  obtain ⟨hbin,hr⟩ := hq
  have hs : ∀ U ∈ Q, U.card ∈ Finset.Icc 1 (b-1) :=
    fun U hu => Finset.mem_Icc.mpr (hbin.2.2.2.2 U hu)
  have hw : (∑ U ∈ V, w U.card) ≤
      K*Real.exp 12 + (L n)^4*Real.exp (40*Real.sqrt (L n)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hv
      (fun U _ _ => (Real.exp_pos _).le)) ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hs]
    refine le_trans (le_of_eq ?_) (L84_aux15_pk056 u cat)
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ∑ _U ∈ Q.filter (fun U => U.card = i), w i := by
        apply Finset.sum_congr rfl
        intro U hu
        rw [(Finset.mem_filter.mp hu).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hr i hi]
  have point : ∀ U ∈ V, 4*((M:ℝ)/K-U.card) ≤
      (l+14)+Real.exp (-l-15)*w U.card := by
    intro U _
    unfold w
    rw [← Real.exp_add]
    linarith only [Real.add_one_le_exp (-l-15+4*((M:ℝ)/K-U.card))]
  have hsum := Finset.sum_le_sum point
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, mul_comm (V.card : ℝ)] at hsum
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le))
theorem L84_aux17_pk056 (hn : cutoff ≤ n) :
    1 < (n:ℝ) ∧ 10^20 ≤ L n ∧ (693/1000)*L n ≤ Real.log n ∧
    Real.log n ≤ (694/1000)*L n := by
  have hit : ∀ j m : ℕ, m ≤ (fun x : ℕ => 2 ^ x)^[j] m := by
    intro j m
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  have large : ∀ m : ℕ, 70 ≤ m →
      ∃ q : ℕ, 10^20 ≤ q ∧ (fun x : ℕ => 2 ^ x)^[5] m = 2^q := by
    intro m hm
    refine ⟨(fun x : ℕ => 2 ^ x)^[4] m,?_,Function.iterate_succ_apply' _ 4 m⟩
    rw [Function.iterate_succ_apply]
    have hl : 10^20 ≤ 2^m := le_trans (by norm_num : (10:ℕ)^20 ≤ 2^70)
      (Nat.pow_le_pow_right (by norm_num) hm)
    exact hl.trans (hit 3 _)
  obtain ⟨q,hq,he⟩ := large 10000 (by norm_num)
  have hn' : 2^q ≤ n := le_trans he.symm.le hn
  have hl' : (2:ℝ)^q ≤ n := by exact_mod_cast hn'
  have ha : (0:ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog := Real.log_le_log (by positivity) hl'
  rw [Real.log_pow] at hlog
  have hq' : (10:ℝ)^20 ≤ q := by exact_mod_cast hq
  have hL : 10^20 ≤ L n := hq'.trans ((le_div_iff₀ ha).mpr hlog)
  have hL0 : 0 ≤ L n := by linarith only [hL]
  have hh : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  refine ⟨?_,hL,?_,?_⟩
  · have h2 : (2:ℝ) ≤ n := by
      have h2n : 2 ≤ n := le_trans (by norm_num : 2 ≤ (10:ℕ)^20) (hq.trans (Nat.lt_two_pow_self.le.trans hn'))
      exact_mod_cast h2n
    linarith only [h2]
  · nlinarith only [hh,mul_le_mul_of_nonneg_left
      (show 693/1000 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) hL0]
  · nlinarith only [hh,mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 694/1000 by linarith only [Real.log_two_lt_d9]) hL0]
theorem L84_aux18_pk056 (hn : cutoff ≤ n) :
    0 ≤ Real.log (L n) ∧ Real.log (L n) ≤ 2*Real.sqrt (L n) ∧
    10^10*Real.sqrt (L n) ≤ L n ∧
    2*L n - L n/10^7 ≤ g n ∧ g n ≤ 2*L n := by
  have hl := (L84_aux17_pk056 hn).2.1
  have hl1 : 1 ≤ L n := by linarith only [hl]
  have hl0 : 0 < L n := by linarith only [hl]
  have hs : Real.sqrt (L n) ≤ L n / 10^10 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hl hl0.le]
  have hlog := Real.log_nonneg hl1
  have hup := Real.log_le_self (Real.sqrt_nonneg (L n))
  rw [Real.log_sqrt hl0.le] at hup
  have ha : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have ha0 : (0:ℝ) < Real.log 2 := by linarith only [ha]
  have hr : 2*Real.log (L n)/Real.log 2 ≤ 4*Real.log (L n) := by
    apply (div_le_iff₀ ha0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ha hlog]
  refine ⟨hlog,by linarith only [hup],by linarith only [hs],?_⟩
  unfold g
  constructor
  · linarith only [hr,hl,hs,hup]
  · have hh : 0 ≤ 2*Real.log (L n)/Real.log 2 := by positivity
    linarith only [hh]
theorem L84_aux19_pk056 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) :
    2 ≤ b ∧ (1999/1000)*L n ≤ b ∧
    ∀ i ∈ Finset.Icc 1 (b-1), 0 < r i →
      (2-1/10^6)*L n ≤ i ∧ (i:ℝ) ≤ (2+1/10^6)*L n := by
  have hl := (L84_aux17_pk056 hn).2.1
  obtain ⟨_,_,hs,hg,hg'⟩ := L84_aux18_pk056 hn
  have hb := abs_le.mp h.1
  have hm := abs_le.mp u.params.2.2.2.1
  refine ⟨?_,by linarith only [hb.1,hl,hg],?_⟩
  · exact_mod_cast (by linarith only [hb.1,hl,hg] : (2:ℝ) ≤ b)
  intro i hi hr
  have hh := abs_le.mp (u.prof.1.2.2.1 i hi hr)
  constructor <;> linarith only [hl,hs,hg,hg',hm.1,hm.2,hh.1,hh.2]
theorem L84_aux20 (hn : cutoff ≤ n) :
    (L n)^4*Real.exp (40*Real.sqrt (L n)) ≤ powN n (1/1000) ∧
    10^10*L n ≤ powN n (2/100) := by
  obtain ⟨hn',hl,ha,_⟩ := L84_aux17_pk056 hn
  obtain ⟨_,hh,hs,_⟩ := L84_aux18_pk056 hn
  have hl0 : 0 < L n := by linarith only [hl]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  unfold powN
  constructor
  · rw [Real.rpow_def_of_pos hn0, ← Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp]
    norm_num
    linarith only [hl,ha,hh,hs]
  · have he : (10:ℝ)^10*L n ≤ (L n)^2 := by
      nlinarith only [hl,mul_le_mul_of_nonneg_left hl hl0.le]
    refine he.trans ?_
    rw [Real.rpow_def_of_pos hn0, ← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    norm_num
    linarith only [hl,ha,hh,hs]
theorem L84_aux21 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {i j : Item n}
    (hi : i ∈ (denseTrial b k y H M K r).C) (hj : j ∈ (denseTrial b k y H M K r).C)
    {t : ℝ} (ht : powN n (8/100) ≤ t) (hs : (M:ℝ)-cores i.2 j.2 ≤ t) :
    ((j.1 \ i.1).card : ℝ) ≤ 313/100*t / L n ∧
    ((i.1 \ j.1).card : ℝ) ≤ 313/100*t / L n := by
  obtain ⟨hb,hb',_⟩ := L84_aux19_pk056 hn h u
  obtain ⟨he,hd⟩ := L84_aux11_pk056 hb u hi hj
  obtain ⟨hn',hl,_⟩ := L84_aux17_pk056 hn
  have hl0 : 0 < L n := by linarith only [hl]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  have hpow : 10^10*L n*powN n (6/100) ≤ t := by
    apply le_trans _ ht
    refine (mul_le_mul_of_nonneg_right (L84_aux20 hn).2
      (show 0 ≤ powN n (6/100) by unfold powN; positivity)).trans ?_
    unfold powN
    rw [← Real.rpow_add hn0, show (2:ℝ)/100 + 6/100 = 8/100 by norm_num]
  have hb0 : 0 < (b:ℝ) := by linarith only [hb',hl]
  have ht0 : 0 ≤ t := le_trans (by unfold powN; positivity) ht
  have hp : 0 ≤ powN n (6/100) := by unfold powN; positivity
  have hdi : ((j.1 \ i.1).card : ℝ) ≤ 313/100*t / L n := by
    rw [le_div_iff₀ hl0]
    by_cases hh : ((j.1 \ i.1).card:ℝ) ≤ 2*powN n (6/100)
    · linarith only [hpow,ht0,mul_le_mul_of_nonneg_right hh hl0.le]
    · have h0 := sub_nonneg.mpr (not_le.mp hh).le
      have hh' := mul_le_mul_of_nonneg_right hb' h0
      linarith only [hh',hd,hpow,hs,ht0]
  rw [he]
  exact ⟨hdi,hdi⟩
theorem L84_aux22 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {i : Item n}
    (hi : i ∈ (denseTrial b k y H M K r).C)
    {t : ℝ} (ht : powN n (8/100) ≤ t) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ((((denseTrial b k y H M K r).C.filter fun j =>
      (M:ℝ)-cores i.2 j.2 ≤ t).image Prod.fst).card : ℝ) ≤
    Real.exp (x*(313/100*t / L n)+((available b H).card:ℝ)*Real.exp (-x)+
      (z*(313/100*t / L n)+(i.1.card:ℝ)*Real.exp (-z))) := by
  apply L84_aux14_pk056 _ _ _ _ _ _ hx hz
  intro E he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hj,hs⟩ := Finset.mem_filter.mp hj
  refine ⟨?_,L84_aux21 hn h u hi hj ht hs⟩
  change j ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hj
  exact (L84_aux4_pk056 (k:=k) (y:=y) (M:=M) (K:=K) u.he (Finset.mem_filter.mp hj).2.1).2.1
theorem L84_aux23 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {i : Item n}
    (hi : i ∈ (denseTrial b k y H M K r).C) :
    ((available b H).card:ℝ) ≤ 2*powN n (1512/1000) ∧ (i.1.card:ℝ) ≤ n := by
  have hn' := (L84_aux17_pk056 hn).1.le
  have hy := h.2.2.2
  constructor
  · have hp : (H.card:ℝ) ≤ powN n (1512/1000) :=
      u.hg.1.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hy]))
    have hq : ((available b H \ H).card : ℝ) ≤ powN n (1512/1000) :=
      u.hg.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
    have he := Finset.card_sdiff_add_card_eq_card
      (show H ⊆ available b H from Finset.subset_union_left)
    rw [← he,Nat.cast_add]
    linarith only [hp,hq]
  · change i ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hi
    have hk := (L84_aux4_pk056 u.he (Finset.mem_filter.mp hi).2.1).2.2.1
    have hn'' := u.hk.2.1
    exact Nat.cast_le.mpr (by omega)
theorem L84_aux24 : Real.exp (-10) ≤ 1/10000 := by
  have he : (10000:ℝ) ≤ Real.exp 10 := by
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (show (27:ℝ)/10 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 10
    rw [← Real.exp_nat_mul] at hx
    norm_num at hx
    linarith only [hx]
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith only [he]
theorem L84_aux25 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {i : Item n}
    (hi : i ∈ (denseTrial b k y H M K r).C)
    {t l : ℝ} (ht : powN n (8/100) ≤ t) (hl : 0 ≤ l)
    (he : (n:ℝ)*Real.exp (-l) = t) :
    ((((denseTrial b k y H M K r).C.filter fun j =>
      (M:ℝ)-cores i.2 j.2 ≤ t).image Prod.fst).card : ℝ) ≤
      Real.exp (((512/1000*Real.log n+2*l+20)*(313/100*t/L n)) + t/1000) := by
  have hn' := (L84_aux17_pk056 hn).1
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  have hln := (Real.log_pos hn').le
  let z := l+10
  let x := 512/1000*Real.log n+z
  have hz : 0 ≤ z := by unfold z; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  refine (L84_aux22 hn h u hi ht x z hx hz).trans (Real.exp_le_exp.mpr ?_)
  obtain ⟨ha,hb⟩ := L84_aux23 hn h u hi
  have h1 := mul_le_mul_of_nonneg_right ha (Real.exp_pos (-x)).le
  have h2 := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-z)).le
  have h3 : (n:ℝ)*Real.exp (-z) ≤ t/10000 := by
    unfold z
    rw [show -(l+10) = -l + (-10) by ring,Real.exp_add, ← mul_assoc,he]
    have ht0 : 0 ≤ t := le_trans (by unfold powN; positivity) ht
    linarith only [mul_le_mul_of_nonneg_left L84_aux24 ht0]
  have h4 : powN n (1512/1000)*Real.exp (-x) = (n:ℝ)*Real.exp (-z) := by
    unfold powN x
    rw [Real.rpow_def_of_pos hn0,← Real.exp_add,
      show Real.log n*(1512/1000) + -(512/1000*Real.log n+z) =
        Real.log n + (-z) by ring, Real.exp_add, Real.exp_log hn0]
  rw [mul_assoc, h4] at h1
  have ht0 : 0 ≤ t := le_trans (by unfold powN; positivity) ht
  have heq : x+z = 512/1000*Real.log n+2*l+20 := by unfold x z; ring
  rw [← heq, add_mul x z]
  linarith only [h1,h2,h3,ht0]
theorem L84_aux26 (hn : cutoff ≤ n) {l : ℝ} (hl : 0 ≤ l) (hln : l ≤ Real.log n) :
    let p : ℝ := if l ≤ 1000 then 112/100+l/1000 else 55/10
    p ≤ 55/10 ∧
    (512/1000*Real.log n + 2*l + 20)*(313/100) ≤ p * L n ∧
    p + 1/2 ≤ min l (12/100*Real.log n) - 70/100 -
      87/1000*(l+14) - 1/10000*(l+10) + max 0 (391/100-l) := by
  obtain ⟨_,hL,hlow,hup⟩ := L84_aux17_pk056 hn
  dsimp only
  split
  next he =>
    have hmin : l ≤ min l (12/100*Real.log n) :=
      le_min le_rfl (by linarith only [he,hlow,hL])
    constructor
    · linarith only [he]
    constructor
    · have hnn := mul_nonneg hl (show 0 ≤ L n by linarith only [hL])
      linarith only [he,hL,hup,hnn]
    · have hh := le_max_left (0:ℝ) (391/100-l)
      have hh' := le_max_right (0:ℝ) (391/100-l)
      linarith only [hmin,hh,hh']
  next he =>
    refine ⟨le_rfl,by linarith only [hL,hup,hln],?_⟩
    have hmin : 12/100*l ≤ min l (12/100*Real.log n) :=
      le_min (by linarith only [hl]) (by linarith only [hln])
    linarith only [hmin,he,le_max_left (0:ℝ) (391/100-l)]
theorem L84_aux27 (hn : cutoff ≤ n) (u : Batch n b k y H M K r) :
    (L n)^4 * Real.exp (40*Real.sqrt (L n)) ≤ (K:ℝ) * Real.exp 12 := by
  obtain ⟨hn',hL,_,_⟩ := L84_aux17_pk056 hn
  have hM : 85*(n:ℝ) ≤ 100*M := by exact_mod_cast u.params.1
  have hK : 0 < (K:ℝ) := by exact_mod_cast u.params.2.2.1
  have hg := (L84_aux18_pk056 hn).2.2.2.2
  have hμ := (abs_le.mp u.params.2.2.2.1).2
  have hmax : (M:ℝ) ≤ 3*L n*K := (div_le_iff₀ hK).mp (by linarith only [hL,hg,hμ])
  have hL0 : 0 < L n := by linarith only [hL]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  have hpow : 10^10*L n*powN n (1/1000) ≤ n := by
    refine (mul_le_mul_of_nonneg_right (L84_aux20 hn).2
      (show 0 ≤ powN n (1/1000) by unfold powN; positivity)).trans ?_
    unfold powN
    rw [← Real.rpow_add hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hn'.le
      (by norm_num : (2:ℝ)/100+1/1000 ≤ 1)).trans (Real.rpow_one _).le
  have hle : powN n (1/1000) ≤ K := by
    apply le_of_mul_le_mul_left _ hL0
    linarith only [hpow,hM,hmax,mul_pos hL0 hK]
  refine (L84_aux20 hn).1.trans (hle.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 12) hK.le,hK]
theorem L84_aux28 {V : Fam n} (μ : ℝ) :
    ((μ-1)/2)*(∑ U ∈ V, (U.card:ℝ)) -
      μ/2*(∑ U ∈ V, (μ-(U.card:ℝ))) ≤ ∑ U ∈ V, d U.card := by
  rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro U _
  unfold d
  rw [Nat.cast_choose_two]
  nlinarith only [sq_nonneg (μ-(U.card:ℝ))]
theorem L84_aux29 (hn : cutoff ≤ n) (u : Batch n b k y H M K r)
    (cat : Catalog n) {R : Block n} {Q V : Fam n}
    (hq : Q ∈ shapes R K (b-1) r) (hv : V ⊆ Q)
    (l : ℝ) (hl : 0 ≤ l)
    (hsize : ((M:ℝ)/K)*V.card ≤ 1001/1000*(∑ U ∈ V, (U.card:ℝ))) :
    let μ := (M:ℝ)/K
    let z := ∑ U ∈ V, (U.card:ℝ)
    Real.log 2 * ((μ-1)/2*z - ∑ U ∈ V, d U.card) ≤
      87/1000*(l+14)*z+1/100*((n:ℝ)*Real.exp (-l)) := by
  let μ := (M:ℝ)/K
  let z := ∑ U ∈ V, (U.card:ℝ)
  have hK : 0 < (K:ℝ) := by exact_mod_cast u.params.2.2.1
  have hm : 0 ≤ μ := by unfold μ; positivity
  have hM : μ*K ≤ n := by
    unfold μ
    rw [div_mul_cancel₀ _ hK.ne']
    exact Nat.cast_le.mpr u.params.2.1
  have ha : 0 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hz : 0 ≤ z := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hE : Real.exp (-3) ≤ 1/19 := by
    have he : (19:ℝ) ≤ Real.exp 3 := by
      have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
        (show (27:ℝ)/10 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 3
      rw [← Real.exp_nat_mul] at hx
      norm_num at hx
      linarith only [hx]
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [he]
  have hE' : Real.exp (-l-15)*Real.exp 12 ≤ Real.exp (-l) * (1/19) := by
    rw [← Real.exp_add,show -l-15+12 = -l + -3 by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
  have hdev := L84_aux16_pk056 u cat hq hv l
  have he := mul_le_mul_of_nonneg_left (L84_aux27 hn u) (Real.exp_pos (-l-15)).le
  have hf := mul_le_mul_of_nonneg_left hE' (Nat.cast_nonneg K)
  have hdev' : 4*(∑ U ∈ V, (μ - U.card)) ≤ (l+14)*V.card+
      2/19*K*Real.exp (-l) := by
    unfold μ
    linarith only [hdev,he,hf]
  have hdev'' := mul_le_mul_of_nonneg_left hdev' hm
  have hs := mul_le_mul_of_nonneg_left hsize (show 0 ≤ l+14 by linarith only [hl])
  have hq' := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-l)).le
  have hraw : (μ-1)/2*z - (∑ U ∈ V, d U.card) ≤
      1001/8000*(l+14)*z+1/76*((n:ℝ)*Real.exp (-l)) := by
    change μ*V.card ≤ 1001/1000*z at hsize
    change (l+14)*(μ*V.card) ≤ (l+14)*(1001/1000*z) at hs
    have heq : (μ-1)/2*z - μ/2*(∑ U ∈ V, (μ-(U.card:ℝ))) ≤ ∑ U ∈ V, d U.card :=
      L84_aux28 μ
    linarith only [heq,hdev'',hs,hq']
  have hx := mul_le_mul_of_nonneg_left hraw ha
  have h1 : 0 ≤ (l+14)*z := by positivity
  have h2 : 0 ≤ (n:ℝ)*Real.exp (-l) := by positivity
  have h3 : Real.log 2 ≤ 694/1000 := by linarith only [Real.log_two_lt_d9]
  change Real.log 2 * ((μ-1)/2*z - ∑ U ∈ V, d U.card) ≤ _
  change _ ≤ 87/1000*(l+14)*z+1/100*((n:ℝ)*Real.exp (-l))
  linarith only [hx,h1,h2,mul_le_mul_of_nonneg_right h3 h1,mul_le_mul_of_nonneg_right h3 h2]
theorem L84_aux30 {α β : Type} [DecidableEq β] (C : Finset α)
    (B : Finset β) (f : α → β) (w : α → ℝ) (W : β → ℝ)
    (hf : ∀ i ∈ C, f i ∈ B)
    (hs : ∀ b ∈ B, (∑ i ∈ C with f i = b, w i) ≤ W b) :
    (∑ i ∈ C, w i) ≤ ∑ b ∈ B, W b := by
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  exact Finset.sum_le_sum hs
theorem L84_aux31 {α β : Type} [DecidableEq β] (C : Finset α)
    (B : Finset β) (f : α → β) (w : α → ℝ) (W : ℝ)
    (hf : ∀ i ∈ C, f i ∈ B)
    (hs : ∀ b ∈ B, (∑ i ∈ C with f i = b, w i) ≤ W) :
    (∑ i ∈ C, w i) ≤ (B.card:ℝ)*W := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact L84_aux30 C B f w (fun _ => W) hf hs
theorem L84_aux32 {α β γ : Type} [DecidableEq β] [DecidableEq γ] (C : Finset α)
    (S : Finset β) (T : β → Finset γ) (f : α → β → γ) (w : β → γ → ℝ)
    (W : ℝ) (hW : 0 ≤ W)
    (hf : ∀ i ∈ C, ∀ x ∈ S, f i x ∈ T x)
    (hinj : ∀ i ∈ C, ∀ j ∈ C, (∀ x ∈ S, f i x = f j x) → i = j)
    (hs : ∀ x ∈ S, (∑ a ∈ T x, Real.exp (w x a)) ≤ W) :
    (∑ i ∈ C, Real.exp (∑ x ∈ S, w x (f i x))) ≤ W^S.card := by
  induction S using Finset.induction_on generalizing C with
  | empty =>
    have hh : C.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
      hinj i hi j hj (by simp))
    simpa using (show (C.card:ℝ) ≤ 1 by exact_mod_cast hh)
  | @insert x S hx ih =>
    have hmem : x ∈ insert x S := Finset.mem_insert.mpr (Or.inl rfl)
    have hsub : S ⊆ insert x S := fun _ hy => Finset.mem_insert.mpr (Or.inr hy)
    have hle : (∑ a ∈ T x, Real.exp (w x a) * W^S.card) ≤ W^(insert x S).card := by
      rw [← Finset.sum_mul]
      have hmul := mul_le_mul_of_nonneg_right (hs x hmem) (pow_nonneg hW S.card)
      simpa [hx,pow_succ,mul_comm] using hmul
    refine le_trans (L84_aux30 C (T x) (fun i => f i x) _
      (fun a => Real.exp (w x a)*W^S.card) (fun i hi => hf i hi x hmem) ?_) hle
    intro a _
    let D := C.filter fun i => f i x = a
    have hD : D ⊆ C := Finset.filter_subset _ _
    have hi : ∀ i ∈ D, ∀ j ∈ D, (∀ y ∈ S, f i y = f j y) → i = j := by
      intro i hi j hj he
      apply hinj i (hD hi) j (hD hj)
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y
        exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
      exact he y h
    have hrec := ih D (fun i hi y hy => hf i (hD hi) y (hsub hy)) hi
      (fun y hy => hs y (hsub hy))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hrec (Real.exp_pos (w x a)).le)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [hx, (Finset.mem_filter.mp hi).2, Real.exp_add]
theorem L84_aux33 {U : Block n} (hL : 0 ≤ L n) (hu : 2*(U.card:ℝ) ≤ 3*L n)
    (p : Fin n → Fin n) (hp : ∀ x ∈ U, ∀ y ∈ U, p x = p y) :
    Real.log 2 * d U.card ≤ ∑ x ∈ U, if p x = x then 0 else 3/4*Real.log n := by
  have ha : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl : L n*Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  have hone : (U.filter fun x => p x = x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hpx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hpy⟩ := Finset.mem_filter.mp hy
    exact hpx.symm.trans ((hp x hx y hy).trans hpy)
  have hcount : ((U.filter fun x => p x = x).card:ℝ) +
      ((U.filter fun x => ¬ p x = x).card:ℝ) = U.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (fun x => p x = x)
  have hreal : ((U.filter fun x => p x = x).card:ℝ) ≤ 1 := by exact_mod_cast hone
  have ht : (U.card:ℝ) - 1 ≤ ((U.filter fun x => ¬ p x = x).card:ℝ) := by
    linarith only [hreal,hcount]
  have ht' : Real.log 2 * ((U.card:ℝ)/2) ≤ 3/4*Real.log n := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu ha.le]
  have hmul := mul_le_mul_of_nonneg_left ht (mul_nonneg ha.le
    (by positivity : 0 ≤ (U.card:ℝ)/2))
  have hmul' := mul_le_mul_of_nonneg_right ht'
    (Nat.cast_nonneg (U.filter fun x => ¬ p x = x).card)
  calc
    _ ≤ ∑ _x ∈ U.filter (fun x => ¬ p x = x), 3/4*Real.log n := by
      rw [Finset.sum_const,nsmul_eq_mul,d,Nat.cast_choose_two]
      linarith only [hmul,hmul']
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : p x = x <;> simp [he]
theorem L84_aux34 {P V : Fam n} (hp : disj P) (hv : disj V)
    (hL : 0 ≤ L n)
    (hs : ∀ U ∈ P, ∀ W ∈ V, 2*((U ∩ W).card:ℝ) ≤ 3*L n)
    (p : Fin n → Fin n)
    (hc : ∀ U ∈ P, ∀ W ∈ V, ∀ x ∈ U ∩ W, ∀ y ∈ U ∩ W, p x = p y) :
    Real.log 2 * ((inside V ∩ inside P).card:ℝ) ≤
      ∑ x ∈ unionV V, if p x = x then 0 else 3/4*Real.log n := by
  let cell := fun a : Block n × Block n => a.1 ∩ a.2
  let cost := fun x => if p x = x then (0:ℝ) else 3/4*Real.log n
  have ha : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl : L n*Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  have hx : 0 ≤ Real.log n := by rw [← hl]; exact mul_nonneg hL ha.le
  have hd : (↑(P ×ˢ V) : Set (Block n × Block n)).PairwiseDisjoint cell := by
    intro a ha b hb hne
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_inter.mp hy
    exact hne (Prod.ext (L84_aux2_pk056 hp ha₁ hb₁ h1 h3) (L84_aux2_pk056 hv ha₂ hb₂ h2 h4))
  have hsub : (P ×ˢ V).biUnion cell ⊆ unionV V := by
    apply Finset.biUnion_subset.mpr
    intro a ha x hx
    exact L84_aux1_pk056.mpr ⟨_,(Finset.mem_product.mp ha).2,(Finset.mem_inter.mp hx).2⟩
  have hpair : inside V ∩ inside P ⊆ (P ×ˢ V).biUnion (fun a => pairs (cell a)) := by
    intro e he
    obtain ⟨hv',hp'⟩ := Finset.mem_inter.mp he
    obtain ⟨U,hu,heU⟩ := Finset.mem_biUnion.mp hp'
    obtain ⟨W,hw,heW⟩ := Finset.mem_biUnion.mp hv'
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp heU
    have h3 := (Finset.mem_powersetCard.mp heW).1
    exact Finset.mem_biUnion.mpr ⟨(U,W),Finset.mem_product.mpr ⟨hu,hw⟩,
      Finset.mem_powersetCard.mpr ⟨fun _ hh => Finset.mem_inter.mpr ⟨h1 hh,h3 hh⟩,h2⟩⟩
  have hh := (Finset.card_le_card hpair).trans Finset.card_biUnion_le
  have hpos : ∀ x ∈ unionV V, x ∉ (P ×ˢ V).biUnion cell → 0 ≤ cost x := by
    intro x _ _
    unfold cost
    split <;> positivity
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) ha.le)
    (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub hpos))
  rw [Nat.cast_sum,Finset.mul_sum,Finset.sum_biUnion hd]
  apply Finset.sum_le_sum
  intro a h
  obtain ⟨hu,hw⟩ := Finset.mem_product.mp h
  rw [pairs,Finset.card_powersetCard]
  exact L84_aux33 hL (hs _ hu _ hw) p (hc _ hu _ hw)
theorem L84_aux35 {Q : Fam n} (hq : disj Q) :
    ((inside Q).card:ℝ) = ∑ U ∈ Q, d U.card := by
  have hd : (Q : Set (Block n)).PairwiseDisjoint pairs := by
    intro U hu V hv hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨he,hc⟩ := Finset.mem_powersetCard.mp he
    have hf := (Finset.mem_powersetCard.mp hf).1
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact hne (L84_aux2_pk056 hq hu hv (he hx) (hf hx))
  unfold inside
  rw [Finset.card_biUnion hd, Nat.cast_sum]
  simp only [pairs,Finset.card_powersetCard,d]
theorem L84_aux36 {V : Fam n} (hh : capOK H V) :
    ((inside V ∩ inside H).card:ℝ) ≤ 4*(V.card:ℝ) := by
  have hs : inside V ∩ inside H ⊆ V.biUnion (fun U => pairs U ∩ inside H) := by
    intro e he
    obtain ⟨he,hf⟩ := Finset.mem_inter.mp he
    obtain ⟨U,hu,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨U,hu,Finset.mem_inter.mpr ⟨he,hf⟩⟩
  have hc := (Finset.card_le_card hs).trans
    (Finset.card_biUnion_le_card_mul V (fun U => pairs U ∩ inside H) 4 hh)
  rw [mul_comm]
  exact_mod_cast hc
theorem L84_aux37 {P V : Fam n} (hv : disj V) (hh : capOK H V) :
    (∑ U ∈ V, d U.card) ≤ ((inside V \ (inside P ∪ inside H)).card:ℝ) +
      ((inside V ∩ inside P).card:ℝ) + 4*(V.card:ℝ) := by
  have hs : inside V ∩ (inside P ∪ inside H) ⊆
      inside V ∩ inside P ∪ inside V ∩ inside H := by
    intro e he
    simp only [Finset.mem_inter,Finset.mem_union] at he ⊢
    tauto
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hn := Finset.card_sdiff_add_card_inter (inside V) (inside P ∪ inside H)
  have hl : ((inside V).card:ℝ) ≤ ((inside V \ (inside P ∪ inside H)).card:ℝ) +
      ((inside V ∩ inside P).card:ℝ) + ((inside V ∩ inside H).card:ℝ) := by
    exact_mod_cast (by omega : (inside V).card ≤ (inside V \ (inside P ∪ inside H)).card +
      (inside V ∩ inside P).card + (inside V ∩ inside H).card)
  rw [← L84_aux35 hv]
  linarith only [hl,L84_aux36 hh]
theorem L84_aux38 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {R : Block n} {Q V : Fam n}
    (hq : Q ∈ shapes R K (b-1) r) (hv : V ⊆ Q) :
    disj V ∧ ((unionV V).card:ℝ) = (∑ U ∈ V, (U.card:ℝ)) ∧
    (2-1/10^6)*L n*V.card ≤ ((unionV V).card:ℝ) ∧
    ((unionV V).card:ℝ) ≤ (2+1/10^6)*L n*V.card ∧
    ((M:ℝ)/K)*V.card ≤ 1001/1000*((unionV V).card:ℝ) := by
  simp only [shapes,bins,Finset.mem_filter] at hq
  have hd : disj V := fun _ hx _ hy hne => hq.1.2.1 (hv hx) (hv hy) hne
  have hsum : ((unionV V).card:ℝ) = (∑ U ∈ V, (U.card:ℝ)) := by
    rw [L84_aux3_pk056 hd,Nat.cast_sum]
  have hs : ∀ U ∈ V, (2-1/10^6)*L n ≤ U.card ∧ (U.card:ℝ) ≤ (2+1/10^6)*L n := by
    intro U hu
    have hi := Finset.mem_Icc.mpr (hq.1.2.2.2.2 U (hv hu))
    refine (L84_aux19_pk056 hn h u).2.2 U.card hi ?_
    rw [← hq.2 U.card hi]
    exact Finset.card_pos.mpr ⟨U,Finset.mem_filter.mpr ⟨hv hu,rfl⟩⟩
  have hlow : (2-1/10^6)*L n*V.card ≤ ((unionV V).card:ℝ) := by
    rw [hsum,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun U hu => (hs U hu).1)
  have hhigh : ((unionV V).card:ℝ) ≤ (2+1/10^6)*L n*V.card := by
    rw [hsum,mul_comm _ (V.card:ℝ),← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun U hu => (hs U hu).2)
  have hμ := (abs_le.mp u.params.2.2.2.1).2
  have hg := (L84_aux18_pk056 hn).2.2.2.2
  have hL := (L84_aux17_pk056 hn).2.1
  have hh : (M:ℝ)/K ≤ 1001/1000*((2-1/10^6)*L n) := by linarith only [hμ,hg,hL]
  refine ⟨hd,hsum,hlow,hhigh,?_⟩
  linarith only [hlow,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg V.card)]
theorem L84_aux39 {P V : Fam n} :
    agreeCost H P V = Real.exp (-(Real.log 2) * ((inside V \ (inside P ∪ inside H)).card:ℝ)) := by
  unfold agreeCost pwr
  rw [mul_comm, Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),
    one_div]
  simp
theorem L84_aux40 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R : Block n} {P Q V : Fam n}
    (hp : disj P) (hq : Q ∈ shapes R K (b-1) r) (hv : V ⊆ Q)
    (hh : capOK H V)
    (hs : ∀ U ∈ P, ∀ W ∈ V, 2*((U ∩ W).card:ℝ) ≤ 3*L n)
    (p : Fin n → Fin n)
    (hc : ∀ U ∈ P, ∀ W ∈ V, ∀ x ∈ U ∩ W, ∀ y ∈ U ∩ W, p x = p y)
    (l : ℝ) (hl : 0 ≤ l) :
    agreeCost H P V ≤ Real.exp
      (((-(Real.log 2))*(((M:ℝ)/K-1)/2)+87/1000*(l+14)+1/10000)*(unionV V).card +
        1/100*((n:ℝ)*Real.exp (-l))) *
      Real.exp (∑ x ∈ unionV V, if p x = x then 0 else 3/4*Real.log n) := by
  obtain ⟨hd,hz,hlo,_,hμ⟩ := L84_aux38 hn h u hq hv
  have hL := (L84_aux17_pk056 hn).2.1
  have ha : 0 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h1 := L84_aux34 hp hd (by linarith only [hL]) hs p hc
  have h2 := mul_le_mul_of_nonneg_left (L84_aux37 (P := P) hd hh) ha
  have h3 := L84_aux29 hn u cat hq hv l hl (hz ▸ hμ)
  dsimp only at h3
  rw [← hz] at h3
  have hh' : 4*Real.log 2 ≤ (1/10000)*((2-1/10^6)*L n) := by
    linarith only [hL,Real.log_two_lt_d9]
  have h4 := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg V.card)
  rw [L84_aux39,← Real.exp_add,Real.exp_le_exp]
  linarith only [h1,h2,h3,h4,hlo]
theorem L84_aux41 (hn : cutoff ≤ n) (u : Batch n b k y H M K r) :
    Real.log n - Real.log (L n) - 2*Real.log 2 ≤
      Real.log 2*(((M:ℝ)/K-1)/2) := by
  have ha : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hμ := (abs_le.mp u.params.2.2.2.1).1
  unfold g at hμ
  have heq : L n*Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  have heq' := div_mul_cancel₀ (2*Real.log (L n)) ha.ne'
  linarith only [mul_le_mul_of_nonneg_right hμ ha.le,heq,heq']
theorem L84_aux42 (hn : cutoff ≤ n) {d : ℝ} (hd : d ≤ 12/100*Real.log n) :
    3*L n*Real.exp (3/4*Real.log n)*(1999/1000*L n) ≤
      1/1000*Real.exp (Real.log n-d) := by
  obtain ⟨_,hl,hn',_⟩ := L84_aux17_pk056 hn
  obtain ⟨_,hlog,hs,_⟩ := L84_aux18_pk056 hn
  have hl0 : 0 < L n := by linarith only [hl]
  have hpt : (L n)^2*Real.exp (3/4*Real.log n) ≤
      Real.exp (Real.log n-d-10) := by
    rw [← Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp]
    norm_num
    linarith only [hl,hn',hlog,hs,hd]
  rw [show Real.log n-d-10 = Real.log n-d + (-10) by ring,Real.exp_add] at hpt
  have hmul := mul_le_mul_of_nonneg_left L84_aux24 (Real.exp_pos (Real.log n-d)).le
  linarith only [hpt,hmul,Real.exp_pos (Real.log n-d)]
theorem L84_aux43 (hn : cutoff ≤ n) (u : Batch n b k y H M K r)
    (l : ℝ) {q : ℕ} (hq : (1999/1000)*L n*q ≤ (n:ℝ)*Real.exp (-l)) :
    (q:ℝ) + 3*L n*Real.exp (3/4*Real.log n) ≤
      Real.exp (Real.log 2*(((M:ℝ)/K-1)/2)+699/1000-min l (12/100*Real.log n)) := by
  let d := min l (12/100*Real.log n)
  obtain ⟨hn',hl,_⟩ := L84_aux17_pk056 hn
  have hl0 : 0 < L n := by linarith only [hl]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  have hz : (n:ℝ)*Real.exp (-l) ≤ Real.exp (Real.log n-d) := by
    have hh := Real.exp_monotone (show Real.log n + -l ≤ Real.log n-d by
      linarith only [show d ≤ l from min_le_left _ _])
    rw [Real.exp_add,Real.exp_log hn0] at hh
    exact hh
  let x := Real.log 2*(((M:ℝ)/K-1)/2)+699/1000-d
  have hb : Real.log n-d + (699/1000-Real.log 2) ≤ x+Real.log (L n)+Real.log 2 := by
    unfold x
    linarith only [L84_aux41 hn u]
  have hc := Real.exp_monotone hb
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hl0,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at hc
  have he : 1005/1000 ≤ Real.exp (699/1000-Real.log 2) := by
    linarith only [Real.add_one_le_exp (699/1000-Real.log 2),Real.log_two_lt_d9]
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (Real.log n-d)).le
  have hr := L84_aux42 hn (show d ≤ 12/100*Real.log n from min_le_right _ _)
  change _ ≤ Real.exp x
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1999/1000*L n)
  linarith only [hq,hz,hc,hm,hr,Real.exp_pos (Real.log n-d)]
theorem L84_aux44 :
    ∃ f : Fam n → Fin n → Block n, ∀ P : Fam n, ∀ x ∈ unionV P,
      f P x ∈ P ∧ x ∈ f P x := by
  have h : ∀ P : Fam n, ∀ x ∈ unionV P, ∃ U ∈ P, x ∈ U :=
    fun _ _ hx => L84_aux1_pk056.mp hx
  choose! f hf using h
  exact ⟨f,hf⟩
theorem L84_aux45 {P : Fam n} (hd : disj P)
    (hL : 1 ≤ 3*L n) (hc : ∀ U ∈ P, (U.card:ℝ) ≤ 3*L n) :
    ∃ ρ : Fin n → Block n, (∀ x, x ∈ ρ x) ∧
      (∀ x, ((ρ x).card:ℝ) ≤ 3*L n) ∧
      (∀ x, ∀ y ∈ ρ x, ρ y = ρ x) ∧
      ∀ U ∈ P, ∀ x ∈ U, ρ x = U := by
  obtain ⟨f,hf⟩ := L84_aux44 (n := n)
  let ρ := fun x : Fin n => if x ∈ unionV P then f P x else ({x} : Block n)
  have hmem : ∀ x, x ∈ ρ x := by
    intro x
    unfold ρ
    split
    next hx => exact (hf P x hx).2
    next => simp
  have heq : ∀ U ∈ P, ∀ x ∈ U, ρ x = U := by
    intro U hu x hx
    have h := L84_aux1_pk056.mpr (show ∃ V ∈ P, x ∈ V from ⟨U,hu,hx⟩)
    unfold ρ
    rw [if_pos h]
    exact L84_aux2_pk056 hd (hf P x h).1 hu (hf P x h).2 hx
  refine ⟨ρ,hmem,?_,?_,heq⟩
  · intro x
    unfold ρ
    split
    next hx => exact hc _ (hf P x hx).1
    next => simpa using hL
  · intro x y hy
    by_cases hx : x ∈ unionV P
    · apply heq _ _ y hy
      unfold ρ
      rw [if_pos hx]
      exact (hf P x hx).1
    · have hyx : y = x := by simpa [ρ,hx] using hy
      rw [hyx]
theorem L84_aux46 (hn : 0 < n) {S : Block n} {P : Fam n}
    (ρ : Fin n → Block n) (hρ : ∀ x, x ∈ ρ x)
    (hr : ∀ x, ∀ y ∈ ρ x, ρ y = ρ x)
    (hp : ∀ U ∈ P, ∀ x ∈ U, ρ x = U)
    {V : Fam n} (hd : disj V) (hs : unionV V = S) :
    ∃ p : Fin n → Fin n, (∀ x ∈ S, p x ∈ S ∧ p x ∈ ρ x ∧ p (p x) = p x) ∧
      (∀ W ∈ V, ∀ x ∈ W, p x ∈ W) ∧
      ∀ U ∈ P, ∀ W ∈ V, ∀ x ∈ U ∩ W, ∀ y ∈ U ∩ W, p x = p y := by
  obtain ⟨f,hf⟩ := L84_aux44 (n := n)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let pick := fun A : Block n => Classical.epsilon fun y => y ∈ A
  let p := fun x => pick (ρ x ∩ f V x)
  have hmem : ∀ x ∈ S, f V x ∈ V ∧ x ∈ f V x := by
    rw [← hs]
    exact hf V
  have hpick : ∀ x ∈ S, p x ∈ ρ x ∧ p x ∈ f V x := by
    intro x hx
    apply Finset.mem_inter.mp
    apply Classical.epsilon_spec
    exact ⟨x, Finset.mem_inter.mpr ⟨hρ x,(hmem x hx).2⟩⟩
  have hf' : ∀ W ∈ V, ∀ x ∈ W, f V x = W := by
    intro W hw x hx
    have hm := hf V x (L84_aux1_pk056.mpr ⟨W,hw,hx⟩)
    exact L84_aux2_pk056 hd hm.1 hw hm.2 hx
  refine ⟨p,?_,?_,?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hpick x hx
    have h3 := (hmem x hx).1
    refine ⟨hs ▸ L84_aux1_pk056.mpr ⟨_,h3,h2⟩,h1,?_⟩
    change pick (ρ (p x) ∩ f V (p x)) = pick (ρ x ∩ f V x)
    rw [hr x _ h1,hf' _ h3 _ h2]
  · intro W hw x hx
    have hm : x ∈ S := hs ▸ L84_aux1_pk056.mpr ⟨_,hw,hx⟩
    have hh := (hpick x hm).2
    rwa [hf' W hw x hx] at hh
  · intro U hu W hw x hx y hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_inter.mp hy
    unfold p
    rw [hp _ hu _ h1,hp _ hu _ h3,hf' _ hw _ h2,hf' _ hw _ h4]
theorem L84_aux47 {γ : Type} {S : Block n} {C : Finset (Fam n)}
    (hd : ∀ V ∈ C, disj V ∧ unionV V = S ∧ ∀ U ∈ V, 0 < U.card)
    (f : Fam n → Fin n → Block n)
    (hf : ∀ V : Fam n, ∀ x ∈ unionV V, f V x ∈ V ∧ x ∈ f V x)
    (label : Fam n → Block n → γ) (hl : ∀ V ∈ C, Set.InjOn (label V) (↑V : Set (Block n)))
    {V W : Fam n} (hv : V ∈ C) (hw : W ∈ C)
    (he : ∀ x ∈ S, label V (f V x) = label W (f W x)) :
    V = W := by
  have hmem : ∀ A ∈ C, ∀ x ∈ S, f A x ∈ A ∧ x ∈ f A x := by
    intro A ha
    rw [← (hd A ha).2.1]
    exact hf A
  have hs : ∀ A ∈ C, ∀ U ∈ A, ∀ x ∈ U, x ∈ S := by
    intro A ha U hu x hx
    rw [← (hd A ha).2.1]
    exact L84_aux1_pk056.mpr ⟨U,hu,hx⟩
  have hxy : ∀ A ∈ C, ∀ x ∈ S, ∀ y ∈ S,
      y ∈ f A x ↔ label A (f A y) = label A (f A x) := by
    intro A ha x hx y hy
    obtain ⟨hx,_⟩ := hmem A ha x hx
    obtain ⟨hy,hy'⟩ := hmem A ha y hy
    constructor
    · intro h
      rw [L84_aux2_pk056 (hd A ha).1 hy hx hy' h]
    · intro h
      rwa [← hl A ha hy hx h]
  have hsame : ∀ x ∈ S, f V x = f W x := by
    intro x hx
    apply Finset.ext
    intro y
    by_cases hy : y ∈ S
    · rw [hxy V hv x hx y hy,hxy W hw x hx y hy,he x hx,he y hy]
    exact ⟨fun h => False.elim (hy (hs V hv _ (hmem V hv x hx).1 y h)),
           fun h => False.elim (hy (hs W hw _ (hmem W hw x hx).1 y h))⟩
  have heq : ∀ A ∈ C, ∀ U ∈ A, ∃ x ∈ S, U = f A x := by
    intro A ha U hu
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((hd A ha).2.2 U hu)
    have hm := hs A ha U hu x hx
    exact ⟨x,hm,L84_aux2_pk056 (hd A ha).1 hu (hmem A ha x hm).1 hx (hmem A ha x hm).2⟩
  apply Finset.ext
  intro U
  constructor
  · intro hu
    obtain ⟨x,hx,hx'⟩ := heq V hv U hu
    rw [hx',hsame x hx]
    exact (hmem W hw x hx).1
  · intro hu
    obtain ⟨x,hx,hx'⟩ := heq W hw U hu
    rw [hx',← hsame x hx]
    exact (hmem V hv x hx).1
theorem L84_aux48 {α : Type} (C : Finset α) (S : Block n) (q : ℕ)
    (ρ : Fin n → Block n) (hρ : ∀ x, ((ρ x).card:ℝ) ≤ 3*L n)
    (a : α → Fin n → ℕ) (p : α → Fin n → Fin n)
    (ha : ∀ V ∈ C, ∀ x ∈ S, a V x < q)
    (hp : ∀ V ∈ C, ∀ x ∈ S, p V x ∈ S ∧ p V x ∈ ρ x ∧
      p V (p V x) = p V x ∧ a V (p V x) = a V x)
    (hi : ∀ V ∈ C, ∀ W ∈ C, (∀ x ∈ S, a V x = a W x) → V = W)
    (hL : 0 ≤ L n) :
    (∑ V ∈ C, Real.exp (∑ x ∈ S, if p V x = x then 0 else 3/4*Real.log n)) ≤
      ((q:ℝ) + 3*L n*Real.exp (3/4*Real.log n))^S.card := by
  let f := fun V x => if p V x = x then Sum.inl (a V x) else Sum.inr (p V x)
  let T := fun x => (Finset.range q).disjSum (ρ x)
  let w := fun (_ : Fin n) => Sum.elim (fun _ : ℕ => (0:ℝ)) (fun _ : Fin n => 3/4*Real.log n)
  have hf : ∀ V ∈ C, ∀ x ∈ S, f V x ∈ T x := by
    intro V hv x hx
    unfold f T
    split
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_range.mpr (ha V hv x hx))
    · exact Finset.inr_mem_disjSum.mpr (hp V hv x hx).2.1
  have hinj : ∀ V ∈ C, ∀ W ∈ C, (∀ x ∈ S, f V x = f W x) → V = W := by
    intro V hv W hw he
    apply hi V hv W hw
    intro x hx
    have h := he x hx
    unfold f at h
    by_cases hvx : p V x = x
    · by_cases hwx : p W x = x
      · rw [if_pos hvx,if_pos hwx] at h; exact Sum.inl.inj h
      · simp [hvx,hwx] at h
    · by_cases hwx : p W x = x
      · simp [hvx,hwx] at h
      have hpx : p V x = p W x := by simpa [hvx,hwx] using h
      obtain ⟨hy,_,hvv,hv'⟩ := hp V hv x hx
      obtain ⟨_,_,hww,hw'⟩ := hp W hw x hx
      have he' := he (p V x) hy
      rw [← hpx] at hww hw'
      unfold f at he'
      rw [if_pos hvv,if_pos hww] at he'
      exact hv'.symm.trans ((Sum.inl.inj he').trans hw')
  have hs : ∀ x ∈ S, (∑ i ∈ T x, Real.exp (w x i)) ≤
      (q:ℝ) + 3*L n*Real.exp (3/4*Real.log n) := by
    intro x _
    unfold T w
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr,Real.exp_zero,Finset.sum_const,nsmul_eq_mul,
      mul_one,Finset.card_range]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hρ x) (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) (L84_aux32 C S T f w _ (by positivity) hf hinj hs)
  apply Finset.sum_congr rfl
  intro V _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p V x = x <;> simp [w,f,h]
theorem L84_aux49 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R : Block n} {P Q V : Fam n}
    (hp : disj P) (hq : Q ∈ shapes R K (b-1) r) (hv : V ⊆ Q)
    (hh : capOK H V)
    (hs : ∀ U ∈ P, ∀ W ∈ V, 2*((U ∩ W).card:ℝ) ≤ 3*L n)
    (ρ : Fin n → Block n) (hρ : ∀ x, x ∈ ρ x)
    (hr : ∀ x, ∀ y ∈ ρ x, ρ y = ρ x)
    (he : ∀ U ∈ P, ∀ x ∈ U, ρ x = U)
    (l : ℝ) (hl : 0 ≤ l) :
    ∃ p : Fin n → Fin n, (∀ x ∈ unionV V, p x ∈ unionV V ∧ p x ∈ ρ x ∧ p (p x) = p x) ∧
      (∀ W ∈ V, ∀ x ∈ W, p x ∈ W) ∧
      agreeCost H P V ≤ Real.exp
        (((-(Real.log 2))*(((M:ℝ)/K-1)/2)+87/1000*(l+14)+1/10000)*(unionV V).card +
          1/100*((n:ℝ)*Real.exp (-l))) *
        Real.exp (∑ x ∈ unionV V, if p x = x then 0 else 3/4*Real.log n) := by
  have hn0 : 0 < n := Nat.cast_pos.mp (show 0 < (n:ℝ) by linarith only [(L84_aux17_pk056 hn).1])
  obtain ⟨p,h1,h2,h3⟩ := L84_aux46 hn0 ρ hρ hr he (L84_aux38 hn h u hq hv).1 rfl
  exact ⟨p,h1,h2,L84_aux40 hn h u cat hp hq hv hh hs p h3 l hl⟩
theorem L84_aux50 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {P : Fam n} {R : Block n}
    (hp : P ∈ shapes R K (b-1) r) :
    disj P ∧ unionV P = R ∧ P.card = K ∧
    ∀ U ∈ P, 0 < U.card ∧ (2-1/10^6)*L n ≤ U.card ∧ (U.card:ℝ) ≤ (2+1/10^6)*L n := by
  simp only [shapes,bins,Finset.mem_filter] at hp
  obtain ⟨⟨_,hd,he,hk,hc⟩,hr⟩ := hp
  refine ⟨hd,he,hk,?_⟩
  intro U hu
  have hi := Finset.mem_Icc.mpr (hc U hu)
  refine ⟨(hc U hu).1,(L84_aux19_pk056 hn h u).2.2 U.card hi ?_⟩
  rw [← hr U.card hi]
  exact Finset.card_pos.mpr ⟨U,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
theorem L84_aux51 {S : Block n} {C : Finset (Fam n)} {q : ℕ}
    (hd : ∀ V ∈ C, disj V ∧ unionV V = S ∧ ∀ U ∈ V, 0 < U.card)
    (label : Fam n → Block n → ℕ)
    (hl : ∀ V ∈ C, Set.InjOn (label V) (↑V : Set (Block n)))
    (hr : ∀ V ∈ C, ∀ U ∈ V, label V U < q)
    (ρ : Fin n → Block n) (hρ : ∀ x, ((ρ x).card:ℝ) ≤ 3*L n)
    (p : Fam n → Fin n → Fin n)
    (hp : ∀ V ∈ C, ∀ x ∈ S, p V x ∈ S ∧ p V x ∈ ρ x ∧ p V (p V x) = p V x)
    (hm : ∀ V ∈ C, ∀ U ∈ V, ∀ x ∈ U, p V x ∈ U)
    (hL : 0 ≤ L n) :
    (∑ V ∈ C, Real.exp (∑ x ∈ S, if p V x = x then 0 else 3/4*Real.log n)) ≤
      ((q:ℝ) + 3*L n*Real.exp (3/4*Real.log n))^S.card := by
  obtain ⟨f,hf⟩ := L84_aux44 (n := n)
  have hf' : ∀ V ∈ C, ∀ x ∈ S, f V x ∈ V ∧ x ∈ f V x := by
    intro V hv
    rw [← (hd V hv).2.1]
    exact hf V
  refine L84_aux48 C S q ρ hρ (fun V x => label V (f V x)) p
    (fun V hv x hx => hr V hv _ (hf' V hv x hx).1) ?_
    (fun _ hv _ hw he => L84_aux47 hd f hf label hl hv hw he) hL
  intro V hv x hx
  obtain ⟨hy,hρ',he⟩ := hp V hv x hx
  obtain ⟨hU,hx'⟩ := hf' V hv x hx
  obtain ⟨hW,hy'⟩ := hf' V hv _ hy
  have hw := hm V hv _ hU x hx'
  exact ⟨hy,hρ',he,congrArg (label V) (L84_aux2_pk056 (hd V hv).1 hW hU hy' hw)⟩
theorem L84_aux52 (hn : cutoff ≤ n) (u : Batch n b k y H M K r)
    (l : ℝ) (S : Block n) (q : ℕ)
    (hq : (1999/1000)*L n*q ≤ (n:ℝ)*Real.exp (-l)) :
    Real.exp (((-(Real.log 2))*(((M:ℝ)/K-1)/2)+87/1000*(l+14)+1/10000)*S.card +
       1/100*((n:ℝ)*Real.exp (-l))) *
      ((q:ℝ)+3*L n*Real.exp (3/4*Real.log n))^S.card ≤
      Real.exp ((70/100-min l (12/100*Real.log n)+87/1000*(l+14))*S.card+
        1/100*((n:ℝ)*Real.exp (-l))) := by
  have hL : 0 ≤ L n := by linarith only [(L84_aux17_pk056 hn).2.1]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (L84_aux43 hn u l hq) S.card) (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) S.card]
theorem L84_aux53 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R S : Block n} {P : Fam n} (hp : P ∈ shapes R K (b-1) r)
    (C : Finset (Fam n)) (q : ℕ)
    (hc : ∀ V ∈ C, unionV V = S ∧ V.card ≤ q ∧ capOK H V ∧
      (∀ U ∈ P, ∀ W ∈ V, 2*((U ∩ W).card:ℝ) ≤ 3*L n) ∧
      ∃ T Q, Q ∈ shapes T K (b-1) r ∧ V ⊆ Q)
    (l : ℝ) (hl : 0 ≤ l) (hq : (1999/1000)*L n*q ≤ (n:ℝ)*Real.exp (-l))
    (label : Fam n → Block n → ℕ)
    (hinj : ∀ V ∈ C, Set.InjOn (label V) (↑V : Set (Block n)))
    (hr : ∀ V ∈ C, ∀ U ∈ V, label V U < q) :
    (∑ V ∈ C, agreeCost H P V) ≤
      Real.exp ((70/100-min l (12/100*Real.log n)+87/1000*(l+14))*S.card+
        1/100*((n:ℝ)*Real.exp (-l))) := by
  obtain ⟨hd,_,_,hsize⟩ := L84_aux50 hn h u hp
  have hL := (L84_aux17_pk056 hn).2.1
  have hmeta : ∀ V ∈ C, disj V ∧ unionV V = S ∧ ∀ U ∈ V, 0 < U.card := by
    intro V hv
    obtain ⟨he,_,_,_,T,Q,hq,hv⟩ := hc V hv
    exact ⟨(L84_aux38 hn h u hq hv).1,he,
      fun U hu => ((L84_aux50 hn h u hq).2.2.2 U (hv hu)).1⟩
  obtain ⟨ρ,hρ,hs,hr',he⟩ := L84_aux45 hd (by linarith only [hL]) (fun U hu =>
    by linarith only [(hsize U hu).2.2,hL])
  let a := Real.exp (((-(Real.log 2))*(((M:ℝ)/K-1)/2)+87/1000*(l+14)+1/10000)*S.card +
       1/100*((n:ℝ)*Real.exp (-l)))
  have hex : ∀ V ∈ C, ∃ p : Fin n → Fin n,
      (∀ x ∈ S, p x ∈ S ∧ p x ∈ ρ x ∧ p (p x) = p x) ∧
      (∀ W ∈ V, ∀ x ∈ W, p x ∈ W) ∧
      agreeCost H P V ≤ a *
        Real.exp (∑ x ∈ S, if p x = x then 0 else 3/4*Real.log n) := by
    intro V hv
    obtain ⟨hS,_,hh,hsize',T,Q,hQ,hV⟩ := hc V hv
    have ha := L84_aux49 hn h u cat hd hQ hV hh hsize' ρ hρ hr' he l hl
    rw [hS] at ha
    exact ha
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  choose! p hpp using hex
  have hsum := L84_aux51 hmeta label hinj hr ρ hs p
    (fun V hv => (hpp V hv).1) (fun V hv => (hpp V hv).2.1) (by linarith only [hL])
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hsum (show 0 ≤ a from
    (Real.exp_pos _).le)) (L84_aux52 hn u l S q hq))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun V hv => (hpp V hv).2.2)
theorem L84_aux54 {P : Fam n} (hd : disj P)
    {U A : Block n} (hu : U ∈ P) (hc : (pairs A ∩ inside H).card ≤ 4) :
    ((A \ (U ∩ A)).card:ℝ)*(((U ∩ A).card:ℝ)-4) ≤
      ((pairs A \ (inside P ∪ inside H)).card:ℝ) := by
  let W := U ∩ A
  let B := A \ W
  have hsub : B ⊆ A := Finset.sdiff_subset
  have hout : ∀ x ∈ B, x ∉ U := by
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hx',hsub hx⟩)
  have hin : W ⊆ U := Finset.inter_subset_left
  have hpair : B.card * W.card ≤ (pairs A \ inside P).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun a => ({a.1,a.2} : Block n))
    · intro a ha
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
      have hne : a.1 ≠ a.2 := fun e => hout _ hx (e.symm ▸ hin hy)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
      · intro x hm
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hsub hx
        · exact (Finset.mem_inter.mp hy).2
      · simp [hne]
      · intro h
        obtain ⟨V,hv,hv'⟩ := Finset.mem_biUnion.mp h
        have hs := (Finset.mem_powersetCard.mp hv').1
        have he := L84_aux2_pk056 hd hv hu (hs (show a.2 ∈ ({a.1,a.2} : Block n) by simp)) (hin hy)
        subst V
        exact hout _ hx (hs (by simp))
    · intro a ha b hb he
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
      obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hb
      change ({a.1,a.2} : Block n) = {b.1,b.2} at he
      have h1 : a.1 ∈ ({b.1,b.2} : Block n) := by rw [← he]; simp
      have h2 : a.2 ∈ ({b.1,b.2} : Block n) := by rw [← he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
      exact Prod.ext (h1.resolve_right (fun h => hout _ hx (h.symm ▸ hin hy')))
        (h2.resolve_left (fun h => hout _ hx' (h ▸ hin hy)))
  have hs : pairs A \ inside P ⊆
      (pairs A \ (inside P ∪ inside H)) ∪ (pairs A ∩ inside H) := by
    intro e he
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at he ⊢
    tauto
  have hle := hpair.trans ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  change (B.card:ℝ)*((W.card:ℝ)-4) ≤ _
  by_cases h : B.card = 0
  · rw [h,Nat.cast_zero,zero_mul]
    positivity
  have hb : (1:ℝ) ≤ B.card := by exact_mod_cast (by omega : 1 ≤ B.card)
  have hle' : (B.card:ℝ)*W.card ≤ ((pairs A \ (inside P ∪ inside H)).card:ℝ)+4 := by
    exact_mod_cast (by omega : B.card * W.card ≤ (pairs A \ (inside P ∪ inside H)).card+4)
  linarith only [hle',hb]
theorem L84_aux55 {Q : Fam n} (hd : disj Q) (F : Fam n) :
    ((inside Q \ F).card:ℝ) = ∑ U ∈ Q, ((pairs U \ F).card:ℝ) := by
  have he : inside Q \ F = Q.biUnion (fun U => pairs U \ F) := by
    apply Finset.ext
    intro e
    simp only [inside,Finset.mem_sdiff,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨U,hu,he⟩,hn⟩
      exact ⟨U,hu,he,hn⟩
    · rintro ⟨U,hu,he,hn⟩
      exact ⟨⟨U,hu,he⟩,hn⟩
  have hh : (Q : Set (Block n)).PairwiseDisjoint (fun U => pairs U \ F) := by
    intro U hu V hv hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1
    have ht := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hf).1).1
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact hne (L84_aux2_pk056 hd hu hv (hs hx) (ht hx))
  rw [he, Finset.card_biUnion hh, Nat.cast_sum]
theorem L84_aux56 {P Q V : Fam n} (hd : disj Q) (hv : V ⊆ Q) :
    agreeCost H P Q = agreeCost H P (Q \ V) * agreeCost H P V := by
  rw [L84_aux39,L84_aux39,L84_aux39,← Real.exp_add,← mul_add,
    L84_aux55 hd,L84_aux55 (Q := Q \ V) (fun _ h _ h' he =>
      hd (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h').1 he),
    L84_aux55 (Q := V) (fun _ h _ h' he => hd (hv h) (hv h') he),
    Finset.sum_sdiff hv]
theorem L84_aux57 {Q C : Fam n} (hd : disj Q)
    (f : Block n → Block n)
    (hf : ∀ A ∈ Q, f A ∈ C ∧ f A ⊆ A)
    (hg : ∀ W ∈ C, ∃ A ∈ Q, f A = W)
    {A : Block n} (ha : A ∈ Q) {x : Fin n} (hx : x ∈ A) :
    x ∈ unionV C ↔ x ∈ f A := by
  constructor
  · intro h
    obtain ⟨W,hw,hx'⟩ := L84_aux1_pk056.mp h
    obtain ⟨B,hb,hb'⟩ := hg W hw
    subst W
    have he := L84_aux2_pk056 hd ha hb hx ((hf B hb).2 hx')
    rwa [he]
  · exact fun h => L84_aux1_pk056.mpr ⟨_,(hf A ha).1,h⟩
theorem L84_aux58 {P Q C : Fam n} (hp : disj P) (hd : disj Q) (hh : capOK H Q)
    (f : Block n → Block n)
    (hf : ∀ A ∈ Q, f A ∈ C ∧ ∃ U ∈ P, f A = U ∩ A)
    (hg : ∀ W ∈ C, ∃ A ∈ Q, f A = W)
    (j : Fin n → Block n) (hj : ∀ A ∈ Q, ∀ x ∈ A, j x = f A) :
    agreeCost H P Q ≤ Real.exp (∑ x ∈ unionV Q \ unionV C,
      -(Real.log 2)*(((j x).card:ℝ)-4)) := by
  have hsub : ∀ A ∈ Q, f A ∈ C ∧ f A ⊆ A := by
    intro A ha
    obtain ⟨hm,U,_,he⟩ := hf A ha
    exact ⟨hm,he.symm ▸ Finset.inter_subset_right⟩
  have heq : unionV Q \ unionV C = Q.biUnion (fun A => A \ f A) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨A,ha,hx⟩ := L84_aux1_pk056.mp hx
      exact Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_sdiff.mpr
        ⟨hx,fun h => hn ((L84_aux57 hd f hsub hg ha hx).mpr h)⟩⟩
    · intro hx
      obtain ⟨A,ha,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨L84_aux1_pk056.mpr ⟨A,ha,hx⟩,
        fun h => hn ((L84_aux57 hd f hsub hg ha hx).mp h)⟩
  have hd' : (Q : Set (Block n)).PairwiseDisjoint (fun A => A \ f A) := by
    intro A ha B hb hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (L84_aux2_pk056 hd ha hb (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1)
  rw [L84_aux39,Real.exp_le_exp, L84_aux55 hd,Finset.mul_sum,heq,Finset.sum_biUnion hd']
  apply Finset.sum_le_sum
  intro A ha
  have he : (∑ x ∈ A \ f A, -(Real.log 2)*(((j x).card:ℝ)-4)) =
      ((A \ f A).card:ℝ)*(-(Real.log 2)*(((f A).card:ℝ)-4)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hj A ha x (Finset.mem_sdiff.mp hx).1]
  rw [he]
  obtain ⟨_,U,hu,heu⟩ := hf A ha
  rw [heu]
  have hnn : 0 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left (L84_aux54 hp hu (hh A ha)) hnn]
theorem L84_aux59 {P C : Fam n} (hp : disj P) {T : Block n}
    (D : Finset (Fam n)) (hnc : ∀ W ∈ C, 0 < W.card)
    (f : Fam n → Block n → Block n)
    (hq : ∀ Q ∈ D, disj Q ∧ unionV Q = T ∧ capOK H Q ∧
      (∀ A ∈ Q, f Q A ∈ C ∧ ∃ U ∈ P, f Q A = U ∩ A) ∧
      ∀ W ∈ C, ∃ A ∈ Q, f Q A = W)
    (W : ℝ) (hW : 0 ≤ W)
    (hs : (∑ U ∈ C, Real.exp (-(Real.log 2)*((U.card:ℝ)-4))) ≤ W) :
    (∑ Q ∈ D, agreeCost H P Q) ≤ W^(T \ unionV C).card := by
  obtain ⟨g,hg⟩ := L84_aux44 (n := n)
  let j := fun Q x => f Q (g Q x)
  have hpart : ∀ Q ∈ D, ∀ A ∈ Q, ∀ x ∈ A, j Q x = f Q A := by
    intro Q hQ A ha x hx
    have hm := hg Q x (L84_aux1_pk056.mpr ⟨A,ha,hx⟩)
    exact congrArg (f Q) (L84_aux2_pk056 (hq Q hQ).1 hm.1 ha hm.2 hx)
  have hsub : ∀ Q ∈ D, ∀ A ∈ Q, f Q A ∈ C ∧ f Q A ⊆ A := by
    intro Q hQ A ha
    obtain ⟨hm,U,_,he⟩ := (hq Q hQ).2.2.2.1 A ha
    exact ⟨hm,by rw [he]; exact Finset.inter_subset_right⟩
  have hm : ∀ Q ∈ D, ∀ x ∈ T, j Q x ∈ C := by
    intro Q hQ x hx
    rw [← (hq Q hQ).2.1] at hx
    exact (hsub Q hQ _ (hg Q x hx).1).1
  have hcover : ∀ Q ∈ D, ∀ U ∈ C, ∀ x ∈ U, j Q x = U := by
    intro Q hQ U hu x hx
    obtain ⟨A,ha,he⟩ := (hq Q hQ).2.2.2.2 U hu
    subst U
    exact hpart Q hQ A ha x ((hsub Q hQ _ ha).2 hx)
  have hmeta : ∀ Q ∈ D, disj Q ∧ unionV Q = T ∧ ∀ A ∈ Q, 0 < A.card := by
    intro Q hQ
    refine ⟨(hq Q hQ).1,(hq Q hQ).2.1,?_⟩
    intro A ha
    have hh := hsub Q hQ A ha
    exact lt_of_lt_of_le (hnc _ hh.1) (Finset.card_le_card hh.2)
  have hi : ∀ Q ∈ D, Set.InjOn (f Q) (↑Q : Set (Block n)) := by
    intro Q hQ A ha B hb he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hnc _ (hsub Q hQ A ha).1)
    exact L84_aux2_pk056 (hq Q hQ).1 ha hb ((hsub Q hQ _ ha).2 hx)
      ((hsub Q hQ _ hb).2 (he ▸ hx))
  have hinj : ∀ A ∈ D, ∀ B ∈ D, (∀ x ∈ T \ unionV C, j A x = j B x) → A = B := by
    intro A ha B hb he
    refine L84_aux47 hmeta g hg f hi ha hb ?_
    intro x hx
    by_cases hc : x ∈ unionV C
    · obtain ⟨U,hu,hx⟩ := L84_aux1_pk056.mp hc
      exact (hcover A ha U hu x hx).trans (hcover B hb U hu x hx).symm
    exact he x (Finset.mem_sdiff.mpr ⟨hx,hc⟩)
  refine le_trans ?_ (L84_aux32 D (T \ unionV C) (fun _ => C) j
    (fun _ U => -(Real.log 2)*((U.card:ℝ)-4)) W hW
    (fun Q hQ x hx => hm Q hQ x (Finset.mem_sdiff.mp hx).1) hinj (fun _ _ => hs))
  apply Finset.sum_le_sum
  intro Q hQ
  obtain ⟨hd,he,hh,hf,hsur⟩ := hq Q hQ
  have h := L84_aux58 hp hd hh (f Q) hf hsur (j Q) (hpart Q hQ)
  rwa [he] at h
theorem L84_aux60 {q : ℕ} :
    ∃ label : Fam n → Block n → ℕ,
      (∀ V : Fam n, Set.InjOn (label V) (↑V : Set (Block n))) ∧
      ∀ V : Fam n, V.card ≤ q → ∀ U ∈ V, label V U < q := by
  let label := fun (V : Fam n) (U : Block n) =>
    if h : U ∈ V then (V.equivFin ⟨U,h⟩).val else 0
  refine ⟨label,?_,?_⟩
  · intro V U hu W hw he
    change U ∈ V at hu
    change W ∈ V at hw
    simp [label,hu,hw] at he
    have hsub : (⟨U,hu⟩ : V) = ⟨W,hw⟩ := V.equivFin.injective (by
      apply Fin.ext
      simpa [label,hu,hw] using he)
    exact congrArg Subtype.val hsub
  · intro V hv U hu
    simpa [label,hu] using lt_of_lt_of_le (V.equivFin ⟨U,hu⟩).isLt hv
theorem L84_aux61 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R S : Block n} {P : Fam n} (hp : P ∈ shapes R K (b-1) r)
    (C : Finset (Fam n)) (q : ℕ)
    (hc : ∀ V ∈ C, unionV V = S ∧ V.card ≤ q ∧ capOK H V ∧
      (∀ U ∈ P, ∀ W ∈ V, 2*((U ∩ W).card:ℝ) ≤ 3*L n) ∧
      ∃ T Q, Q ∈ shapes T K (b-1) r ∧ V ⊆ Q)
    (l : ℝ) (hl : 0 ≤ l) (hq : (1999/1000)*L n*q ≤ (n:ℝ)*Real.exp (-l)) :
    (∑ V ∈ C, agreeCost H P V) ≤
      Real.exp ((70/100-min l (12/100*Real.log n)+87/1000*(l+14))*S.card+
        1/100*((n:ℝ)*Real.exp (-l))) := by
  obtain ⟨label,hi,hr⟩ := L84_aux60 (n := n) (q := q)
  exact L84_aux53 hn h u cat hp C q hc l hl hq label (fun V _ => hi V)
    (fun V hv => hr V (hc V hv).2.1)
theorem L84_aux62 (hn : cutoff ≤ n) (C : Fam n) (l : ℝ)
    (hℓ : l ≤ 92/100*Real.log n)
    (hm : (C.card:ℝ) ≤ n)
    (hc : ∀ W ∈ C, 3*L n ≤ 2*(W.card:ℝ))
    (hs : ((C.filter fun W => ¬ 1998/1000*L n ≤ (W.card:ℝ)).card:ℝ) ≤
      (n:ℝ)*Real.exp (-l)) :
    (∑ W ∈ C, Real.exp (-(Real.log 2)*((W.card:ℝ)-4))) ≤ Real.exp (-l-30) := by
  let p := fun W : Block n => 1998/1000*L n ≤ (W.card:ℝ)
  let w := fun W : Block n => Real.exp (-(Real.log 2)*((W.card:ℝ)-4))
  obtain ⟨hn',hL,hlog,_⟩ := L84_aux17_pk056 hn
  have ha : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl : L n*Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  have h1 : (∑ W ∈ C.filter p, w W) ≤ Real.exp (-l-31) := by
    have hcard := (Nat.cast_le.mpr (Finset.card_filter_le C p) :
      ((C.filter p).card:ℝ) ≤ C.card).trans hm
    have hw : ∀ W ∈ C.filter p, w W ≤ Real.exp (-l-31-Real.log n) := by
      intro W hw
      have he : 1998/1000*L n ≤ (W.card:ℝ) := (Finset.mem_filter.mp hw).2
      apply Real.exp_le_exp.mpr
      linarith only [hℓ,hL,hlog,hl,Real.log_two_lt_d9,mul_le_mul_of_nonneg_right he ha.le]
    have hsum := Finset.sum_le_sum hw
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    refine hsum.trans ((mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_)
    rw [Real.exp_sub,Real.exp_log hn0,mul_div_cancel₀ _ hn0.ne']
  have h2 : (∑ W ∈ C.filter (fun W => ¬ p W), w W) ≤ Real.exp (-l-31) := by
    have hw : ∀ W ∈ C.filter (fun W => ¬ p W), w W ≤ Real.exp (-31-Real.log n) := by
      intro W hw
      have he := hc W (Finset.mem_filter.mp hw).1
      apply Real.exp_le_exp.mpr
      linarith only [hL,hlog,hl,Real.log_two_lt_d9,mul_le_mul_of_nonneg_right he ha.le]
    have hsum := Finset.sum_le_sum hw
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    refine hsum.trans ((mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_)
    rw [mul_assoc,← Real.exp_add,show -l+(-31-Real.log n) = -l-31-Real.log n by ring,
      Real.exp_sub,Real.exp_log hn0,mul_div_cancel₀ _ hn0.ne']
  have h3 : Real.exp (-l-31)*Real.exp 1 = Real.exp (-l-30) := by
    rw [← Real.exp_add,show -l-31+1 = -l-30 by ring]
  rw [← Finset.sum_filter_add_sum_filter_not C p w,← h3]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (-l-31)).le]
theorem L84_aux63 (hn : cutoff ≤ n) {P : Fam n} (hp : disj P) {U V W : Block n}
    (hu : U ∈ P) (hv : V ∈ P) (hw : (W.card:ℝ) ≤ (2+1/10^6)*L n)
    (hU : 3*L n ≤ 2*((U ∩ W).card:ℝ)) (hV : 3*L n ≤ 2*((V ∩ W).card:ℝ)) :
    U = V := by
  by_contra hne
  have hd : Disjoint (U ∩ W) (V ∩ W) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (L84_aux2_pk056 hp hu hv (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
  have hs : (U ∩ W) ∪ (V ∩ W) ⊆ W := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_inter.mp h).2
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hc
  have he : ((U ∩ W).card:ℝ) + ((V ∩ W).card:ℝ) ≤ W.card := by exact_mod_cast hc
  linarith only [hU,hV,hw,he,(L84_aux17_pk056 hn).2.1]
theorem L84_aux64 {P : Fam n} (hd : disj P) {A : Fam n} (ha : A ⊆ P) :
    unionV A ⊆ unionV P ∧ unionV (P \ A) = unionV P \ unionV A ∧
    (unionV (P \ A)).card + (unionV A).card = (unionV P).card := by
  have hs : unionV A ⊆ unionV P := by
    intro x hx
    obtain ⟨U,hu,hx⟩ := L84_aux1_pk056.mp hx
    exact L84_aux1_pk056.mpr ⟨U,ha hu,hx⟩
  have he : unionV (P \ A) = unionV P \ unionV A := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨U,hu,hx⟩ := L84_aux1_pk056.mp hx
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
      apply Finset.mem_sdiff.mpr
      refine ⟨L84_aux1_pk056.mpr ⟨U,hu,hx⟩,?_⟩
      intro h
      obtain ⟨V,hv,hx'⟩ := L84_aux1_pk056.mp h
      exact hn ((L84_aux2_pk056 hd (ha hv) hu hx' hx) ▸ hv)
    · intro hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨U,hu,hx⟩ := L84_aux1_pk056.mp hx
      exact L84_aux1_pk056.mpr ⟨U,Finset.mem_sdiff.mpr ⟨hu,fun h => hn
        (L84_aux1_pk056.mpr ⟨U,h,hx⟩)⟩,hx⟩
  exact ⟨hs,he,by rw [he]; exact Finset.card_sdiff_add_card_eq_card hs⟩
theorem L84_aux65 {P : Fam n} (hd : disj P) {A : Fam n} (ha : A ⊆ P)
    (hs : ∀ U ∈ P, (2-1/10^6)*L n ≤ U.card) (hL : 0 ≤ L n) (D : Block n) :
    (((A.image fun U => U \ D).filter
      fun W => ¬ 1998/1000*L n ≤ (W.card:ℝ)).card) ≤ D.card := by
  let B := A.filter fun U => ¬ 1998/1000*L n ≤ ((U \ D).card:ℝ)
  have hsub : ((A.image fun U => U \ D).filter fun W => ¬ 1998/1000*L n ≤ (W.card:ℝ)) ⊆
      B.image (fun U => U \ D) := by
    intro W hw
    obtain ⟨hw,hlt⟩ := Finset.mem_filter.mp hw
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨U,Finset.mem_filter.mpr ⟨hu,hlt⟩,rfl⟩
  have hh : ∀ U ∈ B, ∃ x ∈ D, x ∈ U := by
    intro U hu
    obtain ⟨hu,hlt⟩ := Finset.mem_filter.mp hu
    by_contra h
    have eq : U \ D = U := by
      apply Finset.ext
      intro x
      exact ⟨fun hx => (Finset.mem_sdiff.mp hx).1,
        fun hx => Finset.mem_sdiff.mpr ⟨hx,fun hd => h ⟨x,hd,hx⟩⟩⟩
    rw [eq] at hlt
    exact hlt (by linarith only [hs U (ha hu),hL])
  have hi : B.card ≤ D.card := by
    by_cases hn : 0 < n
    · letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      choose! f hf using hh
      apply Finset.card_le_card_of_injOn f (fun U hu => (hf U hu).1)
      intro U hu V hv he
      exact L84_aux2_pk056 hd (ha (Finset.mem_filter.mp hu).1) (ha (Finset.mem_filter.mp hv).1)
        (hf U hu).2 (he.symm ▸ (hf V hv).2)
    · have hzero : B.card = 0 := by
        by_contra h0
        obtain ⟨U,hu⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
        obtain ⟨x,_⟩ := hh U hu
        exact hn (lt_of_le_of_lt (Nat.zero_le _) x.isLt)
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hi)
theorem L84_aux66 {P Q : Fam n} (hp : disj P) (hq : disj Q)
    (T : Finset (Block n × Block n))
    (ht : ∀ a ∈ T, a.1 ∈ P ∧ a.2 ∈ Q) :
    let C := T.image (fun a => a.1 ∩ a.2)
    (unionV C).card = ∑ a ∈ T, (a.1 ∩ a.2).card := by
  let cell := fun a : Block n × Block n => a.1 ∩ a.2
  have hd : (T : Set (Block n × Block n)).PairwiseDisjoint cell := by
    intro a ha b hb hne
    obtain ⟨ha₁,ha₂⟩ := ht a ha
    obtain ⟨hb₁,hb₂⟩ := ht b hb
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_inter.mp hy
    exact hne (Prod.ext (L84_aux2_pk056 hp ha₁ hb₁ h1 h3) (L84_aux2_pk056 hq ha₂ hb₂ h2 h4))
  have he : unionV (T.image cell) = T.biUnion cell := by
    apply Finset.ext
    intro x
    rw [L84_aux1_pk056,Finset.mem_biUnion]
    constructor
    · rintro ⟨U,hu,hx⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨a,ha,hx⟩
    · rintro ⟨a,ha,hx⟩
      exact ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hx⟩
  exact (congrArg Finset.card he).trans (Finset.card_biUnion hd)
theorem L84_aux67 {P : Fam n} (hp : disj P) {α : Type} (T : Finset α)
    (f c : α → Block n) (hf : ∀ a ∈ T, f a ∈ P)
    (hc : ∀ a ∈ T, c a ⊆ f a)
    (hi : Set.InjOn f (↑T : Set α)) :
    let A := T.image f
    let C := T.image c
    let D := unionV A \ unionV C
    unionV C ⊆ unionV A ∧ (∀ a ∈ T, f a \ D = c a) ∧
      C = A.image (fun U => U \ D) := by
  let A := T.image f
  let C := T.image c
  let D := unionV A \ unionV C
  have hU : ∀ a ∈ T, ∀ x ∈ c a, x ∈ unionV C :=
    fun a ha x hx => L84_aux1_pk056.mpr ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hx⟩
  have hs : unionV C ⊆ unionV A := by
    intro x hx
    obtain ⟨U,hu,hx⟩ := L84_aux1_pk056.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    exact L84_aux1_pk056.mpr ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hc a ha hx⟩
  have he : ∀ a ∈ T, f a \ D = c a := by
    intro a ha
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      have hm : x ∈ unionV C := by
        by_contra hh
        exact hn (Finset.mem_sdiff.mpr
          ⟨L84_aux1_pk056.mpr ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hx⟩,hh⟩)
      obtain ⟨U,hu,hx'⟩ := L84_aux1_pk056.mp hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
      have heq := hi ha hb (L84_aux2_pk056 hp (hf a ha) (hf b hb) hx (hc b hb hx'))
      rwa [heq]
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨hc a ha hx,fun h => (Finset.mem_sdiff.mp h).2 (hU a ha x hx)⟩
  refine ⟨hs,he,?_⟩
  apply Finset.ext
  intro U
  constructor
  · intro hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,he a ha⟩
  · intro hu
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨a,ha,(he a ha).symm⟩
theorem L84_aux68 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r)
    {R T : Block n} {P Q : Fam n} (hp : P ∈ shapes R K (b-1) r)
    (hq : Q ∈ shapes T K (b-1) r) :
    ∃ J ⊆ P, ∃ D : Block n, ∃ V ⊆ Q,
      let C := (P \ J).image (fun U => U \ D)
      V.card = J.card ∧
      (∀ U ∈ P, ∀ W ∈ V, 2*((U ∩ W).card:ℝ) ≤ 3*L n) ∧
      (∀ W ∈ C, 3*L n ≤ 2*(W.card:ℝ)) ∧
      cores P Q = ((unionV C).card:ℝ) ∧ unionV C ⊆ unionV (Q \ V) ∧
      D.card + (unionV C).card = (unionV (P \ J)).card ∧
      (∀ A ∈ Q \ V, A \ (unionV (Q \ V) \ unionV C) ∈ C ∧
        ∃ U ∈ P, A \ (unionV (Q \ V) \ unionV C) = U ∩ A) ∧
      ∀ W ∈ C, ∃ A ∈ Q \ V, A \ (unionV (Q \ V) \ unionV C) = W := by
  obtain ⟨hd,_,hk,hs⟩ := L84_aux50 hn h u hp
  obtain ⟨hd',_,hk',hs'⟩ := L84_aux50 hn h u hq
  let cell := fun a : Block n × Block n => a.1 ∩ a.2
  let E := (P ×ˢ Q).filter fun a => 3*L n ≤ 2*((a.1 ∩ a.2).card:ℝ)
  let A := E.image Prod.fst
  let B := E.image Prod.snd
  let C := E.image cell
  have hE : ∀ a ∈ E, a.1 ∈ P ∧ a.2 ∈ Q :=
    fun _ ha => Finset.mem_product.mp (Finset.mem_filter.mp ha).1
  have hA : A ⊆ P := Finset.image_subset_iff.mpr (fun a ha => (hE a ha).1)
  have hB : B ⊆ Q := Finset.image_subset_iff.mpr (fun a ha => (hE a ha).2)
  have hlarge : ∀ a ∈ E, 3*L n ≤ 2*((a.1 ∩ a.2).card:ℝ) :=
    fun _ ha => (Finset.mem_filter.mp ha).2
  have hfst : Set.InjOn Prod.fst (↑E : Set (Block n × Block n)) := by
    intro a ha b hb hab
    refine Prod.ext hab (L84_aux63 hn hd' (hE a ha).2 (hE b hb).2
      (hs _ (hE a ha).1).2.2 ?_ ?_)
    · rw [Finset.inter_comm]; exact hlarge _ ha
    · change a.1 = b.1 at hab
      rw [Finset.inter_comm,hab]; exact hlarge _ hb
  have hsnd : Set.InjOn Prod.snd (↑E : Set (Block n × Block n)) := by
    intro a ha b hb hab
    refine Prod.ext (L84_aux63 hn hd (hE a ha).1 (hE b hb).1
      (hs' _ (hE a ha).2).2.2 (hlarge _ ha) ?_) hab
    change a.2 = b.2 at hab
    rw [hab]; exact hlarge _ hb
  let D := unionV A \ unionV C
  have h1 := L84_aux67 hd E Prod.fst cell (fun a ha => (hE a ha).1)
    (fun _ _ => Finset.inter_subset_left) hfst
  have h2 := L84_aux67 hd' E Prod.snd cell (fun a ha => (hE a ha).2)
    (fun _ _ => Finset.inter_subset_right) hsnd
  have he : C = A.image (fun U => U \ D) := h1.2.2
  have hback : ∀ a ∈ E, a.2 \ (unionV B \ unionV C) = cell a := h2.2.1
  have hca : P \ (P \ A) = A := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun h => ⟨hA h,fun hn => hn.2 h⟩⟩
  have hcb : Q \ (Q \ B) = B := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun h => ⟨hB h,fun hn => hn.2 h⟩⟩
  refine ⟨P \ A,Finset.sdiff_subset,D,Q \ B,Finset.sdiff_subset,?_⟩
  dsimp only
  rw [hca,hcb,← he]
  refine ⟨?_,?_,?_,?_,h2.1,Finset.card_sdiff_add_card_eq_card h1.1,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB,hk,hk']
    unfold A B
    rw [Finset.card_image_of_injOn hfst, Finset.card_image_of_injOn hsnd]
  · intro U hu W hw
    obtain ⟨hw,hno⟩ := Finset.mem_sdiff.mp hw
    by_contra hh
    exact hno (Finset.mem_image.mpr ⟨(U,W), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu,hw⟩,(not_le.mp hh).le⟩,rfl⟩)
  · intro W hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    exact hlarge a ha
  · have hc : (unionV C).card = ∑ a ∈ E, (a.1 ∩ a.2).card := L84_aux66 hd hd' E hE
    rw [hc,Nat.cast_sum]
    unfold E
    rw [Finset.sum_filter]
    rfl
  · intro W hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    rw [hback a ha]
    exact ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,a.1,(hE a ha).1,rfl⟩
  · intro W hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨a.2,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hback a ha⟩
theorem L84_aux70 {α β : Type} [DecidableEq β] (C : Finset α)
    (B : Finset β) (f : α → Finset β) (w : α → ℝ) (h R : ℝ)
    (hR : 0 ≤ R) (hf : ∀ i ∈ C, f i ⊆ B)
    (hs : ∀ b ⊆ B, (∑ i ∈ C with f i = b, w i) ≤
      Real.exp ((b.card:ℝ)*(-h))*R) :
    (∑ i ∈ C, w i) ≤ Real.exp ((B.card:ℝ)*Real.exp (-h))*R := by
  refine le_trans (L84_aux30 C B.powerset f w
    (fun b => Real.exp ((b.card:ℝ)*(-h))*R)
    (fun i hi => Finset.mem_powerset.mpr (hf i hi))
    (fun b hb => hs b (Finset.mem_powerset.mp hb))) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (L84_aux12_pk056 B h) hR
theorem L84_aux71 {α β : Type} [DecidableEq β] (C : Finset α)
    (B : Finset β) (f : α → Finset β) (w : α → ℝ) (g h R : ℝ)
    (hf : ∀ i ∈ C, f i ⊆ B)
    (hs : ∀ b ⊆ B, (∑ i ∈ C with f i = b, w i) ≤
      Real.exp (g*b.card+h*(B \ b).card+R)) :
    (∑ i ∈ C, w i) ≤ (Real.exp g + Real.exp h)^B.card * Real.exp R := by
  refine le_trans (L84_aux30 C B.powerset f w
    (fun b => Real.exp (g*b.card+h*(B \ b).card+R))
    (fun i hi => Finset.mem_powerset.mpr (hf i hi))
    (fun b hb => hs b (Finset.mem_powerset.mp hb))) ?_
  have he := Finset.prod_add (fun _ : β => Real.exp g) (fun _ => Real.exp h) B
  rw [Finset.prod_const] at he
  rw [he, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.prod_const, Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, mul_comm g, mul_comm h]
theorem L84_aux72 {p : ℝ} (hp : p ≤ 55/10) :
    Real.exp (-(p+1/2)) + Real.exp (-20) ≤ Real.exp (-(p+4/10)) := by
  have h1 : Real.exp (-(p+1/2)) * (1/10+1) ≤ Real.exp (-(p+4/10)) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/10))
      (Real.exp_pos (-(p+1/2))).le
    rw [← Real.exp_add,show -(p+1/2)+1/10 = -(p+4/10) by ring] at h
    exact h
  have h2 : Real.exp (-20) ≤ Real.exp (-(p+1/2)) * (1/10000) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left L84_aux24 (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hp]
  linarith only [h1,h2,Real.exp_pos (-(p+1/2))]
theorem L84_aux73 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) {R T : Block n} {P Q J V : Fam n}
    (hp : P ∈ shapes R K (b-1) r) (hq : Q ∈ shapes T K (b-1) r)
    (hj : J ⊆ P) (hv : V ⊆ Q) (hcard : V.card = J.card)
    {a s : ℝ} (ha : 0 ≤ a) (hs : a+((unionV J).card:ℝ) = s) :
    (1999/1000)*L n*J.card ≤ s ∧
    a + J.card ≤ (s-((unionV V).card:ℝ)) + 1/10000*((unionV V).card:ℝ) := by
  have hl := (L84_aux17_pk056 hn).2.1
  have h1 := (L84_aux38 hn h u hp hj).2.2.1
  have h2 := (L84_aux38 hn h u hq hv).2.2.2.1
  rw [hcard] at h2
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg J.card)
  have hh0 : 0 ≤ (J.card:ℝ) := Nat.cast_nonneg _
  constructor <;> linarith only [ha,hs,h1,h2,hh,hh0]
theorem L84_aux74 {S T Z : Block n} (hc : Z ⊆ T \ S) (hs : S ⊆ T) :
    S ⊆ T \ Z ∧ (T \ S) \ Z = (T \ Z) \ S := by
  constructor
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨hs hx,fun h => (Finset.mem_sdiff.mp (hc h)).2 hx⟩
  · apply Finset.ext
    intro x
    simp only [Finset.mem_sdiff]
    tauto
theorem L84_aux75 {α : Type} (C : Finset α) (f : α → Fam n)
    (g : α → Fam n) (hg : ∀ i ∈ C, g i ⊆ f i)
    (hi : Set.InjOn f (↑C : Set α)) (P : Fam n) (hd : ∀ i ∈ C, disj (f i))
    (W Z : ℝ) (hW : 0 ≤ W)
    (hv : (∑ V ∈ C.image g, agreeCost H P V) ≤ Z)
    (hs : ∀ V ∈ C.image g,
      (∑ A ∈ (C.filter fun i => g i = V).image (fun i => f i \ V), agreeCost H P A) ≤ W) :
    (∑ i ∈ C, agreeCost H P (f i)) ≤ W * Z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hW)
  rw [Finset.mul_sum]
  refine L84_aux30 C (C.image g) g _ (fun V => W * agreeCost H P V)
    (fun i h => Finset.mem_image.mpr ⟨i,h,rfl⟩) ?_
  intro V hV
  let B := C.filter fun i => g i = V
  have he : ∀ i ∈ B, V ⊆ f i := by
    intro i hi'
    obtain ⟨hi',h⟩ := Finset.mem_filter.mp hi'
    rw [← h]
    exact hg i hi'
  have hu : Set.InjOn (fun i => f i \ V) (↑B : Set α) := by
    intro i hi' j hj' h
    change f i \ V = f j \ V at h
    apply hi (Finset.mem_filter.mp hi').1 (Finset.mem_filter.mp hj').1
    calc
      _ = f i \ V ∪ V := (Finset.sdiff_union_of_subset (he i hi')).symm
      _ = f j \ V ∪ V := by rw [h]
      _ = _ := Finset.sdiff_union_of_subset (he j hj')
  have hcost : 0 ≤ agreeCost H P V := by unfold agreeCost pwr; positivity
  have hle := mul_le_mul_of_nonneg_right (hs V hV) hcost
  rw [Finset.sum_image hu, Finset.sum_mul] at hle
  refine le_trans (le_of_eq ?_) hle
  apply Finset.sum_congr rfl
  intro i hi'
  exact L84_aux56 (hd i (Finset.mem_filter.mp hi').1) (he i hi')
theorem L84_aux76 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R T S : Block n} {P C : Fam n} (hp : P ∈ shapes R K (b-1) r)
    (I : Finset (Item n)) (hI : Set.InjOn Prod.snd (↑I : Set (Item n)))
    (g : Item n → Fam n) (q : ℕ)
    (l : ℝ) (hl : 0 ≤ l) (hq : (1999/1000)*L n*q ≤ (n:ℝ)*Real.exp (-l))
    (hnc : ∀ W ∈ C, 0 < W.card)
    (hs : (∑ W ∈ C, Real.exp (-(Real.log 2)*((W.card:ℝ)-4))) ≤ Real.exp (-l-30))
    (hi : ∀ i ∈ I, i.2 ∈ shapes T K (b-1) r ∧ capOK H i.2 ∧
      g i ⊆ i.2 ∧ unionV (g i) = S ∧ (g i).card = q ∧
      (∀ U ∈ P, ∀ W ∈ g i, 2*((U ∩ W).card:ℝ) ≤ 3*L n) ∧
      (∀ A ∈ i.2 \ g i, A \ (unionV (i.2 \ g i) \ unionV C) ∈ C ∧
        ∃ U ∈ P, A \ (unionV (i.2 \ g i) \ unionV C) = U ∩ A) ∧
      ∀ W ∈ C, ∃ A ∈ i.2 \ g i, A \ (unionV (i.2 \ g i) \ unionV C) = W) :
    (∑ i ∈ I, agreeCost H P i.2) ≤
      Real.exp ((-l-30)*((T \ unionV C) \ S).card +
        ((70/100-min l (12/100*Real.log n)+87/1000*(l+14))*S.card+
          1/100*((n:ℝ)*Real.exp (-l)))) := by
  have hv : (∑ V ∈ I.image g, agreeCost H P V) ≤
      Real.exp ((70/100-min l (12/100*Real.log n)+87/1000*(l+14))*S.card+
        1/100*((n:ℝ)*Real.exp (-l))) := by
    apply L84_aux61 hn h u cat hp _ q _ l hl hq
    intro V hv
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hQ,hh,hg,he,hcard,hc,_⟩ := hi i hi'
    exact ⟨he,hcard.le,fun U hu => hh U (hg hu),hc,T,i.2,hQ,hg⟩
  rw [Real.exp_add]
  refine L84_aux75 I Prod.snd g (fun i hii => (hi i hii).2.2.1) hI P
    (fun i hii => (L84_aux50 hn h u (hi i hii).1).1) _ _ (Real.exp_pos _).le hv ?_
  intro V _
  let B := (I.filter fun i => g i = V).image (fun i => i.2 \ V)
  let F := fun Q : Fam n => fun A : Block n => A \ (unionV Q \ unionV C)
  have he : (T \ S) \ unionV C = (T \ unionV C) \ S := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_sdiff]
    tauto
  rw [mul_comm (-l-30),Real.exp_nat_mul,← he]
  refine L84_aux59 (T := T \ S) (H := H) (L84_aux50 hn h u hp).1 B hnc F ?_
    (Real.exp (-l-30)) (Real.exp_pos _).le hs
  intro Q hQ
  obtain ⟨i,hfiltered,rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨hinI,hg⟩ := Finset.mem_filter.mp hfiltered
  subst V
  obtain ⟨hshape,hcap,hg',hS,_,_,hA,hB⟩ := hi i hinI
  obtain ⟨hd,hT,_⟩ := L84_aux50 hn h u hshape
  have hu := (L84_aux64 hd hg').2.1
  rw [hT,hS] at hu
  exact ⟨fun _ hx _ hy hne => hd (Finset.mem_sdiff.mp hx).1
    (Finset.mem_sdiff.mp hy).1 hne,hu,
    fun _ hx => hcap _ (Finset.mem_sdiff.mp hx).1,hA,hB⟩
theorem L84_aux77 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R T : Block n} {P J : Fam n} (hp : P ∈ shapes R K (b-1) r)
    (hR : R.card = M) (hT : T.card = M) (hJ : J ⊆ P) (D : Block n)
    (I : Finset (Item n)) (hI : Set.InjOn Prod.snd (↑I : Set (Item n)))
    (g : Item n → Fam n) (s t l p : ℝ)
    (ht : (n:ℝ)*Real.exp (-l) = t) (hst : s ≤ t)
    (hl : 0 ≤ l) (hℓ : l ≤ 92/100*Real.log n) (hp' : p ≤ 55/10)
    (hsl : p + 1/2 ≤ min l (12/100*Real.log n) - 70/100 -
      87/1000*(l+14) - 1/10000*(l+10))
    (hi : ∀ i ∈ I, i.2 ∈ shapes T K (b-1) r ∧ capOK H i.2 ∧
      (M:ℝ)-cores P i.2 = s ∧ g i ⊆ i.2 ∧
      let C := (P \ J).image (fun U => U \ D)
      (g i).card = J.card ∧
      (∀ U ∈ P, ∀ W ∈ g i, 2*((U ∩ W).card:ℝ) ≤ 3*L n) ∧
      (∀ W ∈ C, 3*L n ≤ 2*(W.card:ℝ)) ∧
      cores P i.2 = ((unionV C).card:ℝ) ∧ unionV C ⊆ unionV (i.2 \ g i) ∧
      D.card + (unionV C).card = (unionV (P \ J)).card ∧
      (∀ A ∈ i.2 \ g i, A \ (unionV (i.2 \ g i) \ unionV C) ∈ C ∧
        ∃ U ∈ P, A \ (unionV (i.2 \ g i) \ unionV C) = U ∩ A) ∧
      ∀ W ∈ C, ∃ A ∈ i.2 \ g i, A \ (unionV (i.2 \ g i) \ unionV C) = W) :
    (∑ i ∈ I, agreeCost H P i.2) ≤ Real.exp ((D.card:ℝ)*(-(l+10))) *
      (Real.exp ((J.card:ℝ)*(-(l+10))) * Real.exp (-(p+4/10)*s+t/100)) := by
  by_cases hi0 : I.Nonempty
  case neg =>
    rw [show I = ∅ from by by_contra hne; exact hi0 (Finset.nonempty_iff_ne_empty.mpr hne)]
    simp only [Finset.sum_empty]
    positivity
  let C := (P \ J).image (fun U => U \ D)
  let B := T \ unionV C
  obtain ⟨i0,h0⟩ := hi0
  obtain ⟨hQ,_,hscore,hv,hcard,_,hbig,he,hu,hd,_,_⟩ := hi i0 h0
  obtain ⟨hP,hR',hk,hsize⟩ := L84_aux50 hn h u hp
  have hcore : unionV C ⊆ T := by
    have hq := L84_aux50 hn h u hQ
    rw [← hq.2.1]
    exact fun _ hx => (L84_aux64 hq.1 (Finset.sdiff_subset (s:=i0.2) (t:=g i0))).1 (hu hx)
  have hb : (B.card:ℝ) = s := by
    have ha : (B.card:ℝ) + (unionV C).card = M := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hcore).trans hT
    have he' : cores P i0.2 = ((unionV C).card:ℝ) := he
    linarith only [ha,he',hscore]
  have hdj : (D.card:ℝ) + (unionV J).card = s := by
    have hh := (L84_aux64 hP hJ).2.2
    rw [hR',hR] at hh
    have hN : D.card + (unionV J).card + (unionV C).card = M := by
      change D.card + (unionV C).card = (unionV (P \ J)).card at hd
      omega
    have hN' : (D.card:ℝ) + (unionV J).card + (unionV C).card = M := by exact_mod_cast hN
    have he' : cores P i0.2 = ((unionV C).card:ℝ) := he
    linarith only [hN',he',hscore]
  have hq' := (L84_aux73 hn h u hp hQ hJ hv hcard (Nat.cast_nonneg D.card) hdj).1
  have hq : 1999/1000*L n*J.card ≤ (n:ℝ)*Real.exp (-l) := by rw [ht]; exact hq'.trans hst
  have hl' := (L84_aux17_pk056 hn).2.1
  have hc : ∀ W ∈ C, 0 < W.card := by
    intro W hw
    have hbig' : 3*L n ≤ 2*(W.card:ℝ) := hbig W hw
    exact Nat.cast_pos.mp (by linarith only [hbig',hl'] : (0:ℝ) < W.card)
  have hsmall : (∑ W ∈ C, Real.exp (-(Real.log 2)*((W.card:ℝ)-4))) ≤
      Real.exp (-l-30) := by
    refine L84_aux62 hn C l hℓ ?_ hbig ?_
    · apply Nat.cast_le.mpr
      refine Finset.card_image_le.trans ((Finset.card_le_card Finset.sdiff_subset).trans ?_)
      have hKM : K ≤ M := by
        have hh := L84_aux3_pk056 hP
        rw [hR',hR] at hh
        have hlower : (∑ _U ∈ P, 1) ≤ ∑ U ∈ P, U.card :=
          Finset.sum_le_sum (fun U hU => (hsize U hU).1)
        simpa [← hh,hk] using hlower
      rw [hk]
      exact hKM.trans u.params.2.1
    · have hdel := L84_aux65 hP (show P \ J ⊆ P from Finset.sdiff_subset)
        (fun U hu => (hsize U hu).2.1) (by linarith only [hl']) D
      refine (Nat.cast_le.mpr hdel).trans ?_
      linarith only [hdj,hst,ht,Nat.cast_nonneg (α:=ℝ) (unionV J).card]
  have hmem : ∀ i ∈ I, unionV (g i) ⊆ B := by
    intro i hii
    obtain ⟨hq,_,_,hg,_,_,_,_,hsub,_⟩ := hi i hii
    obtain ⟨hdi,heq,_⟩ := L84_aux50 hn h u hq
    have hs := L84_aux64 hdi hg
    rw [hs.2.1,heq] at hsub
    exact (L84_aux74 hsub (heq ▸ hs.1)).1
  let cost := t/100 - (l+10)*(D.card+J.card:ℝ)
  refine le_trans (L84_aux71 I B (fun i => unionV (g i)) (fun i => agreeCost H P i.2)
    (-(p+1/2)) (-20) cost hmem ?_) ?_
  · intro S hS
    let A := I.filter fun i => unionV (g i) = S
    by_cases ha : A.Nonempty
    case neg =>
      change (∑ i ∈ A, agreeCost H P i.2) ≤ _
      rw [show A = ∅ from by by_contra hne; exact ha (Finset.nonempty_iff_ne_empty.mpr hne)]
      simp only [Finset.sum_empty]
      positivity
    have hIn : Set.InjOn Prod.snd (↑A : Set (Item n)) := fun _ hx _ hy he =>
      hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he
    refine le_trans (L84_aux76 hn h u cat (T:=T) (S:=S) hp A hIn g J.card l hl hq hc hsmall ?_) ?_
    · intro i hii
      obtain ⟨hii,hg⟩ := Finset.mem_filter.mp hii
      obtain ⟨h1,h2,_,h3,h4,h5,_,_,_,_,h6,h7⟩ := hi i hii
      exact ⟨h1,h2,h3,hg,h4,h5,h6,h7⟩
    · obtain ⟨i,hii⟩ := ha
      obtain ⟨hii,hg⟩ := Finset.mem_filter.mp hii
      obtain ⟨h1,_,_,h2,h3,_⟩ := hi i hii
      have hz := (L84_aux73 hn h u hp h1 hJ h2 h3 (Nat.cast_nonneg D.card) hdj).2
      rw [hg] at hz
      have hz' : ((B \ S).card:ℝ) + S.card = s :=
        (show ((B \ S).card:ℝ) + S.card = B.card by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hS).trans hb
      have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ l+10 by linarith only [hl])
      have hx := mul_le_mul_of_nonneg_right hsl (Nat.cast_nonneg S.card)
      apply Real.exp_le_exp.mpr
      unfold cost
      change (-l-30)*((B \ S).card:ℝ) + _ ≤ _
      linarith only [hh,hx,ht,hz',congrArg (fun x : ℝ => l*x) hz']
  · refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (L84_aux72 hp') B.card) (Real.exp_pos cost).le) ?_
    rw [← Real.exp_nat_mul,hb,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    unfold cost
    exact le_of_eq (congrArg Real.exp (by ring))
theorem L84_aux78 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    {R T : Block n} {P : Fam n} (hp : P ∈ shapes R K (b-1) r)
    (hR : R.card = M) (hT : T.card = M)
    (I : Finset (Item n)) (hI : Set.InjOn Prod.snd (↑I : Set (Item n)))
    (s t l p : ℝ) (ht : (n:ℝ)*Real.exp (-l) = t) (hst : s ≤ t)
    (hl : 0 ≤ l) (hℓ : l ≤ 92/100*Real.log n) (hp' : p ≤ 55/10)
    (hsl : p + 1/2 ≤ min l (12/100*Real.log n) - 70/100 -
      87/1000*(l+14) - 1/10000*(l+10))
    (hi : ∀ i ∈ I, i.2 ∈ shapes T K (b-1) r ∧ capOK H i.2 ∧ (M:ℝ)-cores P i.2 = s) :
    (∑ i ∈ I, agreeCost H P i.2) ≤ Real.exp (-(p+4/10)*s+11/1000*t) := by
  have hex := fun i hii => L84_aux68 hn h u hp (hi i hii).1
  choose! J hJ D V hV hx using hex
  let W := Real.exp (-(p+4/10)*s+t/100)
  let U := (Finset.univ : Block n)
  have hmain : (∑ i ∈ I, agreeCost H P i.2) ≤
      Real.exp (P.card*Real.exp (-(l+10))) * (Real.exp (U.card*Real.exp (-(l+10))) * W) := by
    refine L84_aux70 I P J _ _ _ (by unfold W; positivity) hJ ?_
    intro A hA
    let B := I.filter fun i => J i = A
    rw [mul_comm (Real.exp ((A.card:ℝ)*(-(l+10)))),mul_assoc, mul_comm W]
    refine L84_aux70 B U D _ _ _ (by unfold W; positivity) (fun _ _ => Finset.subset_univ _) ?_
    intro X _
    let F := B.filter fun i => D i = X
    have sub : F ⊆ I := fun _ hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
    have hIn : Set.InjOn Prod.snd (↑F : Set (Item n)) :=
      fun _ hx _ hy he => hI (sub hx) (sub hy) he
    refine L84_aux77 hn h u cat hp hR hT hA X F hIn V s t l p ht hst hl hℓ hp' hsl ?_
    intro i hii
    obtain ⟨hb,hD⟩ := Finset.mem_filter.mp hii
    obtain ⟨hi',hJ'⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2,h3⟩ := hi i hi'
    refine ⟨h1,h2,h3,hV i hi',?_⟩
    rw [← hD,← hJ']
    exact hx i hi'
  refine hmain.trans ?_
  have hU : U.card = n := by simp [U]
  have hP : P.card ≤ n := by
    obtain ⟨hd,he,_,hs⟩ := L84_aux50 hn h u hp
    have hle : (∑ _U ∈ P, 1) ≤ ∑ U ∈ P, U.card := Finset.sum_le_sum (fun U hu => (hs U hu).1)
    rw [← L84_aux3_pk056 hd,he,hR] at hle
    exact (show P.card ≤ M by simpa using hle).trans u.params.2.1
  have hPt : (P.card:ℝ)*Real.exp (-(l+10)) ≤ (n:ℝ)*Real.exp (-(l+10)) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP) (Real.exp_pos _).le
  have ht0 : 0 ≤ t := by rw [← ht]; positivity
  have hNt : (n:ℝ)*Real.exp (-(l+10)) ≤ t/10000 := by
    rw [show -(l+10) = -l + (-10) by ring,Real.exp_add, ← mul_assoc,ht]
    linarith only [mul_le_mul_of_nonneg_left L84_aux24 ht0]
  unfold W
  rw [hU,← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
  linarith only [hPt,hNt,ht0]
theorem L84_aux79 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    (i : Item n) (hi : i ∈ (denseTrial b k y H M K r).C)
    (I : Finset (Item n)) (s t l p : ℝ)
    (ht : (n:ℝ)*Real.exp (-l) = t) (hst : s ≤ t) (ht' : powN n (8/100) ≤ t)
    (hl : 0 ≤ l) (hℓ : l ≤ 92/100*Real.log n) (hp' : p ≤ 55/10)
    (hpl : (512/1000*Real.log n + 2*l + 20)*(313/100) ≤ p * L n)
    (hsl : p + 1/2 ≤ min l (12/100*Real.log n) - 70/100 -
      87/1000*(l+14) - 1/10000*(l+10))
    (hI : ∀ j ∈ I, j ∈ (denseTrial b k y H M K r).C ∧ (M:ℝ) - cores i.2 j.2 = s) :
    (∑ j ∈ I, agreeCost H i.2 j.2) ≤ Real.exp (p*(t-s)+12/1000*t-4/10*s) := by
  let D := I.image Prod.fst
  have hC : (D.card:ℝ) ≤ Real.exp (p*t+t/1000) := by
    have hsub : D ⊆ ((denseTrial b k y H M K r).C.filter fun j =>
        (M:ℝ)-cores i.2 j.2 ≤ t).image Prod.fst := by
      intro E hE
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hj,he⟩ := hI j hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,he.le.trans hst⟩,rfl⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((L84_aux25 hn h u hi ht' hl ht).trans (Real.exp_le_exp.mpr ?_))
    have ht0 : 0 ≤ t := by rw [← ht]; positivity
    have hL : 0 < L n := by linarith only [(L84_aux17_pk056 hn).2.1]
    refine add_le_add ?_ le_rfl
    rw [← mul_div_assoc, div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hpl ht0]
  let Z := Real.exp (-(p+4/10)*s+11/1000*t)
  have hZ : (D.card:ℝ)*Z ≤ Real.exp (p*(t-s)+12/1000*t-4/10*s) := by
    refine le_trans (mul_le_mul_of_nonneg_right hC (show 0 ≤ Z from (Real.exp_pos _).le)) ?_
    unfold Z
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  refine le_trans (L84_aux31 I D Prod.fst _ Z
    (fun j hj => Finset.mem_image.mpr ⟨j,hj,rfl⟩) ?_) hZ
  intro E hE
  let B := I.filter fun j => j.1 = E
  have hIn : Set.InjOn Prod.snd (↑B : Set (Item n)) := by
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hE
  have hj' := (hI j hj).1
  change i ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hi
  change j ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hj'
  obtain ⟨_,hi',hp,_⟩ := Finset.mem_filter.mp hi
  have hR := (L84_aux4_pk056 u.he hi').2.2.2.1
  have hT := (L84_aux4_pk056 u.he (Finset.mem_filter.mp hj').2.1).2.2.2.1
  rw [hje] at hT
  refine L84_aux78 hn h u cat hp hR hT B hIn s t l p ht hst hl hℓ hp' hsl ?_
  intro a ha
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha,hs⟩ := hI a ha
  change a ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at ha
  obtain ⟨_,_,hq,had⟩ := Finset.mem_filter.mp ha
  rw [he] at hq
  exact ⟨hq,had.1,hs⟩
theorem L84_aux80 (hn : cutoff ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ (n:ℝ)/50) :
    let t := max s (powN n (8/100))
    ∃ l : ℝ, (n:ℝ)*Real.exp (-l) = t ∧ 391/100 ≤ l ∧ l ≤ 92/100*Real.log n := by
  obtain ⟨hn',hl,ha,_⟩ := L84_aux17_pk056 hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  let t := max s (powN n (8/100))
  have hlo : powN n (8/100) ≤ t := le_max_right _ _
  have ht : 0 < t := lt_of_lt_of_le (by unfold powN; positivity) hlo
  have hu : t ≤ (n:ℝ)/50 := by
    refine max_le hs' ?_
    have hh : Real.exp (8/100*Real.log n) ≤ Real.exp (-10)*n := by
      have hh' : 8/100*Real.log n ≤ -10+Real.log n := by linarith only [hl,ha]
      have h := Real.exp_monotone hh'
      rwa [Real.exp_add,Real.exp_log hn0] at h
    unfold powN
    rw [Real.rpow_def_of_pos hn0,mul_comm]
    linarith only [hh,mul_le_mul_of_nonneg_right L84_aux24 hn0.le,hn0]
  have he50 : Real.exp (391/100) ≤ 50 := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1
    have h2 : (1+9/100+(9/200)^2) ≤ Real.exp (9/100) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/200+1)
        (Real.add_one_le_exp (9/200)) 2
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh
      linarith only [hh]
    have he : Real.exp (391/100)*Real.exp (9/100) = Real.exp 4 := by
      rw [← Real.exp_add]; norm_num
    have h3 : 1093/1000 ≤ Real.exp (9/100) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/400+1)
        (Real.add_one_le_exp (9/400)) 4
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh
      linarith only [hh]
    linarith only [he,h1,mul_le_mul_of_nonneg_left h3 (Real.exp_pos (391/100)).le]
  refine ⟨Real.log n-Real.log t,?_,?_,?_⟩
  · rw [show -(Real.log n-Real.log t) = Real.log t-Real.log n by ring,
      Real.exp_sub,Real.exp_log ht,Real.exp_log hn0,mul_div_cancel₀ _ hn0.ne']
  · have h := mul_le_mul he50 hu ht.le (by norm_num)
    rw [← Real.exp_log ht] at h
    rw [← Real.exp_add] at h
    have h' : Real.exp (391/100 + Real.log t) ≤ Real.exp (Real.log n) := by
      rw [Real.exp_log hn0]
      linarith only [h]
    linarith only [Real.exp_le_exp.mp h']
  · have hh := Real.log_le_log (show 0 < powN n (8/100) by unfold powN; positivity) hlo
    unfold powN at hh
    rw [Real.log_rpow hn0] at hh
    linarith only [hh]
theorem L84_aux81 (hn : cutoff ≤ n) (h : Dense n b y)
    (u : Batch n b k y H M K r) (cat : Catalog n)
    (i : Item n) (hi : i ∈ (denseTrial b k y H M K r).C)
    (I : Finset (Item n)) (s : ℕ)
    (hI : ∀ j ∈ I, j ∈ (denseTrial b k y H M K r).C ∧
      98/100*(M:ℝ) < cores i.2 j.2 ∧ (M:ℝ) - cores i.2 j.2 = s) :
    (∑ j ∈ I, agreeCost H i.2 j.2) ≤ Real.exp (6*powN n (8/100)) := by
  by_cases he : I.Nonempty
  case neg =>
    rw [show I = ∅ from by by_contra hne; exact he (Finset.nonempty_iff_ne_empty.mpr hne)]
    simp only [Finset.sum_empty]
    positivity
  obtain ⟨j,hj⟩ := he
  obtain ⟨_,hnear,heq⟩ := hI j hj
  have hM : (M:ℝ) ≤ n := Nat.cast_le.mpr u.params.2.1
  have hs : (s:ℝ) ≤ (n:ℝ)/50 := by linarith only [hM,hnear,heq]
  let t := max (s:ℝ) (powN n (8/100))
  obtain ⟨l,ht,hl,hl'⟩ := L84_aux80 hn (Nat.cast_nonneg s) hs
  have hll : l ≤ Real.log n := by linarith only [hl,hl']
  have hl0 : 0 ≤ l := by linarith only [hl]
  let p : ℝ := if l ≤ 1000 then 112/100+l/1000 else 55/10
  obtain ⟨hp',hpl,hsl⟩ := L84_aux26 hn hl0 hll
  rw [max_eq_left (show 391/100-l ≤ 0 by linarith only [hl]),add_zero] at hsl
  refine le_trans (L84_aux79 hn h u cat i hi I s t l p ht (le_max_left _ _)
    (le_max_right _ _) hl0 hl' hp' hpl hsl (fun j hj =>
      ⟨(hI j hj).1,(hI j hj).2.2⟩)) (Real.exp_le_exp.mpr ?_)
  have hp : p ≤ 55/10 := hp'
  have hw : 0 ≤ powN n (8/100) := by unfold powN; positivity
  have ht' : t ≤ (s:ℝ) + powN n (8/100) :=
    max_le (by linarith only [hw]) (by linarith only [Nat.cast_nonneg (α:=ℝ) s])
  have hs' : (s:ℝ) ≤ t := le_max_left _ _
  linarith only [ht',hw,Nat.cast_nonneg (α:=ℝ) s,
    mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hs')]
theorem L84_aux82 (hn : cutoff ≤ n) :
    ((n:ℝ)+1)*Real.exp (6*powN n (8/100)) ≤ Real.exp (powN n (1/10)) := by
  obtain ⟨hn',hl,_,hu⟩ := L84_aux17_pk056 hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hn']
  have hz : 1 ≤ powN n (8/100) := Real.one_le_rpow hn'.le (by norm_num)
  have hd : 10^10*L n ≤ powN n (2/100) := (L84_aux20 hn).2
  have ha : Real.log ((n:ℝ)+1) ≤ L n+1 := by
    have hle := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity)
      (show (n:ℝ)+1 ≤ 2*n by linarith only [hn'])
    rw [Real.log_mul (by norm_num) hn0.ne'] at hle
    linarith only [hle,Real.log_two_lt_d9,hl,hu]
  have he : powN n (1/10) = powN n (2/100)*powN n (8/100) := by
    unfold powN
    rw [← Real.rpow_add hn0,show (2:ℝ)/100+8/100 = 1/10 by norm_num]
  have hb : 0 ≤ powN n (2/100) - 6 := by linarith only [hl,hd]
  have hc := mul_le_mul_of_nonneg_left hz hb
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity)
    (Real.exp_pos _).ne',Real.log_exp, he]
  linarith only [ha,hl,hd,hc]
theorem L84_aux83 (u : Batch n b k y H M K r)
    (i : Item n) (hi : i ∈ (denseTrial b k y H M K r).C)
    (j : Item n) (hj : j ∈ (denseTrial b k y H M K r).C) :
    ∃ s : ℕ, s ≤ n ∧ (M:ℝ)-cores i.2 j.2 = s := by
  change i ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hi
  change j ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hj
  obtain ⟨_,hi',hp,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,_,hq,_⟩ := Finset.mem_filter.mp hj
  have hR := (L84_aux4_pk056 u.he hi').2.2.2.1
  simp only [shapes,bins,Finset.mem_filter] at hp hq
  have hcore := L84_aux10_pk056 hp.1.2.1 hq.1.2.1
  have hle : cores i.2 j.2 ≤ M := by
    refine hcore.trans (Nat.cast_le.mpr ?_)
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    rw [hp.1.2.2.1,hR]
  let m : ℕ := ∑ a ∈ i.2 ×ˢ j.2, if 3*L n ≤ 2*((a.1 ∩ a.2).card:ℝ)
    then (a.1 ∩ a.2).card else 0
  have hm : (m:ℝ) = cores i.2 j.2 := by
    unfold m cores
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  have hM : m ≤ M := Nat.cast_le.mp (hm.le.trans hle)
  refine ⟨M-m,by have ht := u.params.2.1; omega,?_⟩
  rw [Nat.cast_sub hM,hm]
theorem L84 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (cat : Catalog n)
    (u : Batch n b k y H M K r) :
    (denseTrial b k y H M K r).CloseSum := by
  intro i hi
  let I := (denseTrial b k y H M K r).C.filter
    (fun j => (denseTrial b k y H M K r).near i j)
  have hex : ∀ j ∈ I, ∃ s : ℕ, s ≤ n ∧ (M:ℝ)-cores i.2 j.2 = s :=
    fun j hj => L84_aux83 u i hi j (Finset.mem_filter.mp hj).1
  choose! f hf using hex
  change (∑ j ∈ I, agreeCost H i.2 j.2) ≤ Real.exp (powN n (1/10))
  refine le_trans (L84_aux31 I (Finset.range (n+1)) f _
    (Real.exp (6*powN n (8/100)))
    (fun j hj => Finset.mem_range.mpr (by have hs := (hf j hj).1; omega)) ?_) ?_
  · intro s _
    apply L84_aux81 hn h u cat i hi _ s
    intro j hj
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
    have hh := Finset.mem_filter.mp hj
    exact ⟨hh.1,hh.2,(hf j hj).2.trans (congrArg (fun m : ℕ => (m:ℝ)) he)⟩
  · rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact L84_aux82 hn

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
theorem OMA.solution : OMA.R_erdos_1156_R3_H4_R1.H4 := by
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
  exact ⟨L83 hn h hm cat u ha, L84 hn h hm cat u⟩
