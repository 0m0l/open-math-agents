import FormalConjectures.GreensOpenProblems.«2»

-- Credit: @yuka30240
/-!
# Ordered midpoint configurations and sparse upper ranks

Call a set of points safe at level j if all its points have rank j and no
midpoint of two distinct points is in the host at a strictly higher rank.

H1 aligns dyadic intervals, taking the last rank of each aligned point.
H2 is a phase separation estimate for slowly growing sumsets. The number
of additions is quadratic in the logarithm of the size ratio.
H3 is about a graph of reflections. Small independence number forces
a collection of labels encoded by short signed sums of a smaller set.
H4 is the remaining structural question. A sparse upper part must supply
such collections locally even after an arbitrary translate of a slowly
growing set has been removed. The test sets X include all large interval
cuts. The large collection W occurs on just one earlier level.

For H2 one can average the squared transform of H = R+P. Take P = jV,
1 <= j <= 8r, with 8|P+V| <= 9|P|, then R = iP, 1 <= i <= 32r, with
32|H| <= 33|R|. For H3 use walks of lengths i and i+1 with i < r.
If their endpoints are adjacent and the label does not occur in either
walk, it is an alternating sum of other labels. Otherwise charge that
edge to a letter of a chosen walk to one endpoint. For a label family
free of these relations, minimum degree above 3r would force the sets
reached to at least double at each step. Pack such families greedily
in decreasing order of edge multiplicity.

For H4, for example, one can try B = d^2, a walk length of about
2000 log base two of d, and D = 6 times the product of these plus one.
The scale parameters are free. All occurrences of n • V are repeated
sumsets, with repetitions allowed.

The proof below divides a rank range into d consecutive blocks. When
the upper part is large, pass to it with no change to the bound on
safe sets. Otherwise a phase cut within X loses only a controlled
fraction of points. Its floor parity suffices to keep midpoints
inside the cut for pairs of the same color. Failure of the obstruction
then controls the remaining first block. Pay the larger bound on safe
sets only once per factor d decrease of the number of ranks.
-/

namespace OMA.R_Green2_green_2_R3
open Finset Filter
open scoped Pointwise

/-- Alignment of the original integer host. -/
def H1 : Prop :=
  ∀ A : Finset ℤ, 2 ≤ A.card → ∀ e k : ℕ, 0 < e → 3*A.card ≤ 2^e →
    Green2.maxRestrictedSumAvoidingSubsetSize A ≤ k →
    ∃ S : Finset ℤ, ∃ f : ℤ → ℕ, S.card ≤ A.card ∧ A.card ≤ 4*S.card*(k*e) ∧
      (∀ x ∈ S, f x < k*e) ∧
        (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
          W.card ≤ k)

/-- One phase excludes all of V while retaining many points of S. -/
def H2 : Prop :=
  ∀ S V : Finset ℤ, 0 ∈ V → ∀ r : ℕ, 1 ≤ r →
    S.card ≤ 2^r * V.card → 8*((264*r^2) • V).card ≤ S.card →
    ∃ b : ℝ, (∀ u ∈ V, ¬(1/8 ≤ Int.fract (b*u) ∧ Int.fract (b*u) ≤ 7/8)) ∧
      S.card ≤ 16*(S.filter fun (x:ℤ) => 1/8 ≤ Int.fract (b*x) ∧ Int.fract (b*x) ≤ 7/8).card

/-- Compression of the labels of a reflection graph. -/
def H3 : Prop :=
  ∀ W U : Finset ℤ, ∀ r k B : ℕ, W.card < 2^r → (B*(6*r)+1)*k < W.card →
    (∀ Y ⊆ W, k < Y.card → ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ∃ z ∈ U, x+y = 2*z) →
    ∃ T ⊆ U, T.card ≤ W.card^2 ∧ ∃ J ⊆ T, B*J.card < T.card ∧
      ∀ z ∈ T, ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ 2*r ∧
        b*z ∈ (2*r) • (insert 0 (J ∪ -J))

/-- The remaining ordered problem, with a large gap in the distribution of
ranks and short additive relations in every tested part of the upper tail. -/
def H4 : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ l B : ℕ, 1 ≤ l ∧ 1 ≤ B ∧
    let D := B*(6*l)+1
    let m := (1024*(d+1)^2)^100
    let K := m*(2*D^2)^203
    K ≤ 2^(d^2) ∧ K*D+1 < 2^l ∧
    ∀ k : ℕ, m ≤ k → k ≤ K →
    ∀ S : Finset ℤ, 2^(d^2) < S.card → S.card ≤ 2^(1024*(d+1)^2) →
    ∀ f : ℤ → ℕ, (∀ x ∈ S, f x < d^203) →
    ∀ h : ℕ, 2^(2*d)*(S.filter fun x => h ≤ f x).card < S.card →
      (∀ X ⊆ S, S.card ≤ 2^d * X.card →
        ∀ c : ℤ → ℕ, (∀ x ∈ X, c x < D) →
        (∀ x ∈ X, ∀ y ∈ X, c x = c y → ∀ z ∈ S, x+y = 2*z → z ∈ X) →
        ∀ V : Finset ℤ, 0 ∈ V → ∀ r : ℕ, 1 ≤ r →
          X.card ≤ 2^r * V.card → 8*((264*r^2) • V).card ≤ X.card →
          ∀ b : ℤ, ∃ W ⊆ X, W.card = k*D+1 ∧ ∃ j < h,
            (∀ x ∈ W, f x = j ∧ x-b ∉ V) ∧
            (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → j < f z →
              h ≤ f z ∧ z ∈ X ∧ z-b ∉ V) ∧
            ∃ T ⊆ X, T.card ≤ W.card^2 ∧
              (∀ z ∈ T, h ≤ f z ∧ z-b ∉ V ∧ ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x+y = 2*z) ∧
              ∃ J ⊆ T, B*J.card < T.card ∧ ∀ z ∈ T, ∃ a : ℤ,
                a ≠ 0 ∧ a.natAbs ≤ 2*l ∧ a*z ∈ (2*l) • (insert 0 (J ∪ -J))) →
      ∃ W ⊆ S, k < W.card ∧ ∃ j : ℕ, (∀ x ∈ W, f x = j) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ j

lemma liftMid {X Y Z : ℝ} (h : X+Y = 2*Z)
    (hc : (⌊X⌋ % 2).toNat = (⌊Y⌋ % 2).toNat) :
    Int.fract Z = (Int.fract X + Int.fract Y) / 2 := by
  let d := (⌊X⌋ + ⌊Y⌋) / 2
  have hd : ⌊X⌋ + ⌊Y⌋ = 2*d := by unfold d;omega
  have hi : (⌊X⌋:ℝ) + (⌊Y⌋:ℝ) = 2*(d:ℝ) := by exact_mod_cast hd
  have hz : ⌊Z⌋ = d := Int.floor_eq_iff.mpr (by
    constructor <;> linarith [Int.floor_le X,Int.floor_le Y,
      Int.lt_floor_add_one X,Int.lt_floor_add_one Y])
  unfold Int.fract
  rw [hz]
  linarith

lemma capHigh {S : Finset ℤ} {f : ℤ → ℕ} {k : ℕ}
    (hc :
      (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
        W.card ≤ k)) (j : ℕ) :

      (∀ W ⊆ (S.filter fun x => j ≤ f x), ∀ i : ℕ, (∀ x ∈ W, f x = i) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ (S.filter fun x => j ≤ f x), x+y = 2*z → f z ≤ i) →
        W.card ≤ k) := by
  intro W hW l he h
  have sub := filter_subset (fun x => j ≤ f x) S
  apply hc W (hW.trans sub) l he
  intro x hx y hy hn z hz hxy
  rcases le_total j (f z) with hu|hu
  · exact h x hx y hy hn z (mem_filter.mpr ⟨hz,hu⟩) hxy
  · exact hu.trans (((mem_filter.mp (hW hx)).2).trans_eq (he x hx))

lemma fibre (T : Finset ℤ) (c : ℤ → ℕ) {m n : ℕ} (hc : ∀ x ∈ T, c x < n)
    (hb : m*n < T.card) : ∃ i : ℕ, m < (T.filter fun x => c x = i).card := by
  by_contra! hn
  apply hb.not_ge
  conv_rhs => rhs;rw [← card_range n]
  exact card_le_mul_card_image_of_maps_to (f:=c)
    (fun x hx => mem_range.mpr (hc x hx)) m (fun i _ => hn i)

lemma smallLoss {s x u t d : ℕ} (hd : 5 ≤ d)
    (hx : s ≤ 2^d*x) (hu : 2^(2*d)*u < s)
    (ht : x ≤ 16*(t+u)) : s ≤ 2^(2*d)*t := by
  have hc : 32 ≤ 2^d := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hd
  have h : 32*u < x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
    have hu' : 2^d*(2^d*u) < 2^d*x := by
      rw [← mul_assoc,← pow_add,← two_mul]
      exact hu.trans_le hx
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right u hc)) hu'
  have hx' : x ≤ 32*t := by omega
  rw [two_mul,pow_add,mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ (hx'.trans (Nat.mul_le_mul_right _ hc)))

lemma findPattern (hsep : H2) (hgraph : H3) {S : Finset ℤ} {f : ℤ → ℕ} {d D h k : ℕ}
    {l B : ℕ} (hD : D = B*(6*l)+1) (hsmall : k*D+1 < 2^l)
    (hd : 5 ≤ d) (hc :
      (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
        W.card ≤ k))
    (hu : 2^(2*d)*(S.filter fun x => h ≤ f x).card < S.card)
    (hn : ∀ T ⊆ S, S.card ≤ 2^(2*d)*T.card → (∀ x ∈ T, f x < h) →
      ¬
        (∀ W ⊆ T, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ T, x+y = 2*z → f z ≤ i) →
          W.card ≤ (k*(2*D^2)))) :
    (∀ X ⊆ S, S.card ≤ 2^d * X.card →
      ∀ c : ℤ → ℕ, (∀ x ∈ X, c x < D) →
      (∀ x ∈ X, ∀ y ∈ X, c x = c y → ∀ z ∈ S, x+y = 2*z → z ∈ X) →
      ∀ V : Finset ℤ, 0 ∈ V → ∀ r : ℕ, 1 ≤ r →
        X.card ≤ 2^r * V.card → 8*((264*r^2) • V).card ≤ X.card →
        ∀ b : ℤ, ∃ W ⊆ X, W.card = k*D+1 ∧ ∃ j < h,
          (∀ x ∈ W, f x = j ∧ x-b ∉ V) ∧
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → j < f z →
            h ≤ f z ∧ z ∈ X ∧ z-b ∉ V) ∧
          ∃ T ⊆ X, T.card ≤ W.card^2 ∧
            (∀ z ∈ T, h ≤ f z ∧ z-b ∉ V ∧ ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x+y = 2*z) ∧
            ∃ J ⊆ T, B*J.card < T.card ∧ ∀ z ∈ T, ∃ a : ℤ,
              a ≠ 0 ∧ a.natAbs ≤ 2*l ∧ a*z ∈ (2*l) • (insert 0 (J ∪ -J))) := by
  intro X hX hx c hd' hmid V hv r hr h1 h2 b
  let X0 := X.image (fun x => x-b)
  have hg : Function.Injective (fun (x:ℤ) => x-b) := fun _ _ e => sub_left_inj.mp e
  have hb : X0.card = X.card := card_image_of_injective _ hg
  obtain ⟨a,ha,hsize⟩ := hsep X0 V hv r hr (by rwa [hb]) (by rwa [hb])
  let p (x : ℤ) := a*((x-b:ℤ):ℝ)
  let T := X.filter (fun x => f x < h ∧ 1/8 ≤ Int.fract (p x) ∧ Int.fract (p x) ≤ 7/8)
  let U := S.filter (fun x => h ≤ f x)
  have hT : T ⊆ X := filter_subset _ _
  have hs : S.card ≤ 2^(2*d)*T.card := by
    apply smallLoss hd hx hu
    rw [hb] at hsize
    apply hsize.trans
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_union_le T U)
    rw [← card_image_of_injective (T ∪ U) hg]
    apply card_le_card
    intro z hz
    obtain ⟨hz',hgood⟩ := mem_filter.mp hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz'
    refine mem_image.mpr ⟨x,?_,rfl⟩
    rcases lt_or_ge (f x) h with hlt|hge
    · exact mem_union_left _ (mem_filter.mpr ⟨hx',hlt,hgood⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hX hx',hge⟩)
  have htop (x) (hx' : x ∈ T) : f x < h := (mem_filter.mp hx').2.1
  have hw := hn T (hT.trans hX) hs htop
  push Not at hw
  obtain ⟨A,hA,j,hj,havoid,hcount⟩ := hw
  rw [show k*(2*D^2) = (k*D*2)*D by ring] at hcount
  obtain ⟨i,hi⟩ := fibre A c (fun x hx' => hd' x (hT (hA hx'))) hcount
  let e := fun x => (⌊p x⌋%2).toNat
  obtain ⟨col,hl⟩ := fibre _ e (fun x _ => by unfold e;omega) hi
  let W := (A.filter fun x => c x = i).filter fun x => e x = col
  have hW : W ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have hWX := (hW.trans hA).trans hT
  obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < W.card from lt_of_le_of_lt (Nat.zero_le _) hl)
  have hlvl : j < h := (hj w (hW hw')).symm.trans_lt (htop w (hA (hW hw')))
  have hblock (x) (hxx : x ∈ W) (y) (hyy : y ∈ W) (hne : x ≠ y) (z) (hz : z ∈ S)
      (he : x+y = 2*z) (hlt : j < f z) : h ≤ f z ∧ z ∈ X ∧ z-b ∉ V := by
    have hx' := (mem_filter.mp (hA (hW hxx))).2.2
    have hy' := (mem_filter.mp (hA (hW hyy))).2.2
    obtain ⟨hxi,hxl⟩ := mem_filter.mp hxx
    obtain ⟨hyi,hyl⟩ := mem_filter.mp hyy
    have hcc := (mem_filter.mp hxi).2.trans (mem_filter.mp hyi).2.symm
    have hm : p x+p y = 2*p z := by
      have he' : (x-b:ℤ)+(y-b) = 2*(z-b) := by omega
      have he'' : ((x-b:ℤ):ℝ)+((y-b:ℤ):ℝ) = 2*((z-b:ℤ):ℝ) := by exact_mod_cast he'
      unfold p
      rw [← mul_add,he'']
      ring
    have harc : 1/8 ≤ Int.fract (p z) ∧ Int.fract (p z) ≤ 7/8 := by
      rw [liftMid hm (hxl.trans hyl.symm)]
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    have hz' := hmid x (hWX hxx) y (hWX hyy) hcc z hz he
    refine ⟨le_of_not_gt (fun hlow => ?_),hz',fun hm' => ha _ hm' harc⟩
    exact hlt.not_ge (havoid x (hW hxx) y (hW hyy) hne z (mem_filter.mpr ⟨hz',hlow,harc⟩) he)
  obtain ⟨Z,hZ,hcZ⟩ := exists_subset_card_eq (show k*D+1 ≤ W.card from hl)
  have hzX := hZ.trans hWX
  have hzone (x) (hx' : x ∈ Z) : f x = j ∧ x-b ∉ V :=
    ⟨hj _ (hW (hZ hx')),fun he => ha _ he (mem_filter.mp (hA (hW (hZ hx')))).2.2⟩
  refine ⟨Z,hzX,hcZ,j,hlvl,hzone,
    fun _ hx' _ hy' => hblock _ (hZ hx') _ (hZ hy'),?_⟩
  let R := X.filter fun z => h ≤ f z ∧ z-b ∉ V ∧
    ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ x+y = 2*z
  have bad (Y) (hY : Y ⊆ Z) (hcard : k < Y.card) :
      ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ∃ z ∈ R, x+y = 2*z := by
    by_contra! hno
    apply hcard.not_ge
    apply hc Y (hY.trans (hzX.trans hX)) j (fun x hx' => (hzone x (hY hx')).1)
    intro x hx' y hy' hne z hz he
    apply le_of_not_gt
    intro hlt
    obtain ⟨ha',hz',hb'⟩ := hblock _ (hZ (hY hx')) _ (hZ (hY hy')) hne _ hz he hlt
    exact hno x hx' y hy' hne z (mem_filter.mpr
      ⟨hz',ha',hb',x,hY hx',y,hY hy',hne,he⟩) he
  have hm : (B*(6*l)+1)*k < Z.card := by
    rw [← hD,mul_comm,hcZ];omega
  obtain ⟨F,hF,hF',hJ⟩ := hgraph Z R l k B (hcZ.trans_lt hsmall) hm bad
  exact ⟨F,hF.trans (filter_subset _ _),hF',fun _ hf => (mem_filter.mp (hF hf)).2,hJ⟩

lemma blocks {A : Finset ℤ} {f : ℤ → ℕ} {C F m K B : ℕ}
    (hC : 1 ≤ C) (hF : 1 ≤ F) (hB : K ≤ B)
    (hswitch : ∀ S ⊆ A, B < S.card → ∀ k : ℕ, m ≤ k → k ≤ K →
      (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
        W.card ≤ k) →
      ∀ h : ℕ, C * (S.filter fun x => h ≤ f x).card < S.card →
      ∃ T ⊆ S, S.card ≤ C*T.card ∧ (∀ x ∈ T, f x < h) ∧
        (∀ W ⊆ T, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ T, x+y = 2*z → f z ≤ i) →
          W.card ≤ (k*F)))
    (d r : ℕ) :
    ∀ S ⊆ A, ∀ l k : ℕ, m ≤ k → k*F^r ≤ K →
      (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
        W.card ≤ k) →
      (∀ x ∈ S, l ≤ f x ∧ f x < l + d^r) → S.card ≤ C^(d*r)*B := by
  induction r with
  | zero =>
    intro S _ l k _ hk hc hr
    simp only [pow_zero,mul_one] at hk
    simp only [mul_zero,pow_zero,one_mul]
    have he (x) (hx : x ∈ S) : f x = l := by
      have := hr x hx
      rw [pow_zero] at this;omega
    exact (hc S (Subset.refl _) l he (fun _ _ _ _ _ z hz _ => (he z hz).le)).trans (hk.trans hB)
  | succ r ih =>
    have aux (t : ℕ) :
        ∀ S ⊆ A, ∀ l k : ℕ, m ≤ k → k*F^(r+1) ≤ K →
          (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
            (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
            W.card ≤ k) →
          (∀ x ∈ S, l ≤ f x ∧ f x < l + d^r*t) →
          S.card ≤ C^t * (C^(d*r)*B) := by
      induction t with
      | zero =>
        intro S _ l _ _ _ _ hr
        have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
          have := hr x hx
          rw [mul_zero] at this;omega)
        simp [he]
      | succ t ht =>
        intro S hS l k hm hk hc hr
        let h := l + d^r
        let U := S.filter (fun x => h ≤ f x)
        have hU : U ⊆ S := filter_subset _ _
        have hl : 1 ≤ C^t := Nat.one_le_pow _ _ hC
        rw [pow_succ',mul_assoc]
        rcases le_or_gt S.card (C*U.card) with hbig|hsmall
        · refine hbig.trans (Nat.mul_le_mul_left _
            (ht U (hU.trans hS) h k hm hk (capHigh hc h) ?_))
          intro x hx
          obtain ⟨hx',hx''⟩ := mem_filter.mp hx
          have := (hr x hx').2
          rw [Nat.mul_succ] at this
          exact ⟨hx'', by unfold h;omega⟩
        · by_cases hb : S.card ≤ B
          · apply hb.trans
            exact le_trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hC))
              ((Nat.le_mul_of_pos_left _ hl).trans (Nat.le_mul_of_pos_left _ hC))
          have hk0 : k ≤ K :=
            (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hF)).trans hk
          obtain ⟨T,hT,hs,hr',hc'⟩ := hswitch S hS (by omega) k hm hk0 hc h hsmall
          rw [pow_succ',← mul_assoc] at hk
          have htl := ih T (hT.trans hS) l (k*F)
            (hm.trans (Nat.le_mul_of_pos_right _ hF)) hk hc'
            (fun x hx => ⟨(hr x (hT hx)).1,hr' x hx⟩)
          exact hs.trans (Nat.mul_le_mul_left _ (htl.trans (Nat.le_mul_of_pos_left _ hl)))
    rw [pow_succ d r,Nat.mul_succ,pow_add C,mul_comm (C^(d*r)),mul_assoc (C^d)]
    exact aux d

lemma collapsed (hsep : H2) (hgraph : H3) (hhard : H4) :
    ∀ᶠ d : ℕ in atTop,
    ∀ A : Finset ℤ, A.card ≤ 2^(1024*(d+1)^2) →
      ∀ f : ℤ → ℕ, (∀ x ∈ A, f x < d^203) →

          (∀ W ⊆ A, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
            (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ A, x+y = 2*z → f z ≤ i) →
            W.card ≤ ((1024*(d+1)^2)^100)) →
        A.card ≤ 2^(407*d^2) := by
  filter_upwards [hhard,eventually_ge_atTop 5] with d hd hd'
  obtain ⟨l,B,hl,hB,hsize,hsmall,hstep⟩ := hd
  let D := B*(6*l)+1
  let m := (1024*(d+1)^2)^100
  let F := 2*D^2
  let K := m*F^203
  intro A hA f hr hc
  have hsw (S : Finset ℤ) (hS : S ⊆ A) (hb : 2^(d^2) < S.card)
      (k : ℕ) (hm : m ≤ k) (hk : k ≤ K) (hl :
        (∀ W ⊆ S, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ S, x+y = 2*z → f z ≤ i) →
          W.card ≤ k))
      (h : ℕ) (hu : 2^(2*d)*(S.filter fun x => h ≤ f x).card < S.card) :
      ∃ T ⊆ S, S.card ≤ 2^(2*d)*T.card ∧ (∀ x ∈ T, f x < h) ∧
        (∀ W ⊆ T, ∀ i : ℕ, (∀ x ∈ W, f x = i) →
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ z ∈ T, x+y = 2*z → f z ≤ i) →
          W.card ≤ (k*F)) := by
    by_contra hn
    have hw : k*D+1 < 2^l := (Nat.add_le_add_right (Nat.mul_le_mul_right D hk) 1).trans_lt hsmall
    obtain ⟨W,hW,hk',j,hj,hw⟩ := hstep k hm hk S hb ((card_le_card hS).trans hA)
      f (fun x hx => hr x (hS hx)) h hu (findPattern hsep hgraph rfl hw hd' hl hu
        (fun T ht hx hr' hlow => hn ⟨T,ht,hx,hr',hlow⟩))
    exact hk'.not_ge (hl W hW j hj hw)
  have hf : 1 ≤ F := by change 0 < 2*D^2;positivity
  have he := blocks (C:=2^(2*d)) (F:=F) (K:=K) (B:=2^(d^2))
    (by change 0 < (2:ℕ)^(2*d);positivity) hf hsize hsw d 203 A (Subset.refl _) 0 m le_rfl (le_refl K) hc
    (fun x hx => ⟨Nat.zero_le _,by simpa using hr x hx⟩)
  rw [← pow_mul,← pow_add,show 2*d*(d*203)+d^2 = 407*d^2 by ring] at he
  exact he

lemma shell {N n : ℕ} (hn : 2^(1024*N^2) ≤ n) :
    ∃ d : ℕ, N ≤ d ∧ 2^(1024*d^2) ≤ n ∧ n < 2^(1024*(d+1)^2) := by
  let P := fun d : ℕ => 2^(1024*d^2) ≤ n
  have bound (d : ℕ) (h : P d) : d < n :=
    Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d ≤ 1024*d^2 by nlinarith)).trans h)
  have hN : P N := hn
  let d := Nat.findGreatest P n
  have hd : P d := Nat.findGreatest_spec (bound N hN).le hN
  exact ⟨d,Nat.le_findGreatest (bound N hN).le hN,hd,
    Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) (n:=n)
      (show d < d+1 by omega) (bound d hd))⟩

lemma height {d : ℕ} (hd : 8192^101 ≤ d) (_hd1 : 1 ≤ d) :
    (1024*(d+1)^2)^100 * (1024*(d+1)^2+2) ≤ d^203 := by
  have hu : 1024*(d+1)^2+2 ≤ 8192*d^2 := by nlinarith
  have hv : 1024*(d+1)^2 ≤ 8192*d^2 := by omega
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hv 100) hu).trans
  rw [← pow_succ,mul_pow,← pow_mul]
  apply (Nat.mul_le_mul_right _ hd).trans
  rw [← pow_succ']

lemma total {d : ℕ} (hd : 1 ≤ d) :
    4 * 2^(407*d^2) * d^203 < (2:ℕ)^(1024*d^2) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (4*2^(407*d^2))
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d)).le 203))
  rw [← pow_mul,show (4:ℕ) = 2^2 by decide, ← pow_add,← pow_add]
  exact pow_lt_pow_right₀ (by decide) (by nlinarith)

lemma scaleLog {n u : ℕ} (hn : 1 ≤ n) (hu : n < 2^u) :
    (Real.log (n:ℝ))^100 ≤ ((u^100:ℕ):ℝ) := by
  have ht : (n:ℝ) ≤ 2^u := by exact_mod_cast hu.le
  have hl : Real.log (n:ℝ) ≤ (u:ℝ) := by
    apply (Real.log_le_log (by positivity) ht).trans
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hl 100

theorem main : H1 → H2 → H3 → H4 → type_of% @Green2.green_2 := by
  intro ha hb hg hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (collapsed hb hg hc)
  let L := max (max N (8192^101)) 1
  filter_upwards [eventually_ge_atTop (2^(1024*L^2)),eventually_ge_atTop 2] with n hn hn'
  obtain ⟨d,hd,hlo,hhi⟩ := shell hn
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  have hdN : N ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hd2 : 8192^101 ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  intro A he
  apply le_trans (scaleLog (by omega) hhi)
  suffices (1024*(d+1)^2)^100 ≤ Green2.maxRestrictedSumAvoidingSubsetSize A by
    exact_mod_cast this
  by_contra! hk
  have h3 : 3*A.card ≤ 2^(1024*(d+1)^2+2) := by
    rw [he,pow_add];omega
  obtain ⟨S,f,hs,hsize,hr,hc'⟩ := ha A (by omega) _ _ (by omega) h3 hk.le
  have hh := height hd2 hd1
  have hm := hN d hdN S (hs.trans (he.le.trans hhi.le)) f
    (fun x hx => (hr x hx).trans_le hh) hc'
  have hx := hsize.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hh)
  exact (total hd1).not_ge (hlo.trans (he.ge.trans hx))

end OMA.R_Green2_green_2_R3
