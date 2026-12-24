import OMAStatements.S_ten_equal_spheres_at_most_25_contacts
/-!
# Ten equal spheres have at most 25 contacts

Proof by @brownjasonlee with Codex. Statement by @vmancier.

Suppose a smallest counterexample has n vertices. For n below ten we use
the stronger bound 3n - 6 and start at four vertices. Deleting a vertex
bounds its degree from below. Choose a labelling by decreasing degree
and then lexicographically maximal adjacency. The search branches over
the edges of each possible degree sequence, with residual degree bounds
and a comparison of consecutive tied rows.

For every surviving graph we exhibit a geometric obstruction. These include
three common neighbours of three centres, a regular tetrahedron with an
incompatible fifth point, and configurations ruled out by exact distance
identities. One exceptional case uses two chords of a common circle.

The tables encode witnesses only. The kernel checks the search, every
proposed embedding, and all of the Euclidean inequalities. No classification
by numerical rigidity or enumeration of coordinates is assumed.
-/

namespace Ten
open OMA.S_ten_equal_spheres_at_most_25_contacts
abbrev Graph := ℕ → ℕ → Bool

def deg (G : Graph) (n i : ℕ) := ∑ j ∈ Finset.range n, (G i j).toNat

structure Ordered (G : Graph) (n e : ℕ) : Prop where
  size : 5 ≤ n ∧ n ≤ 10
  many : (if n = 10 then 26 else 3*n-5) ≤ e
  symm : ∀ i j, G i j = G j i
  diag : ∀ i, G i i = false
  degree : ∀ i < n, e - (3*n-9) ≤ deg G n i
  total : ∑ i ∈ Finset.range n, deg G n i = 2*e
  sorted : ∀ i j, i < j → j < n → deg G n j ≤ deg G n i
  lexrow : ∀ i j k : ℕ, i < j → j < n → deg G n i = deg G n j → k < n → k ≠ i → k ≠ j →
    (∀ h < k, h ≠ i → h ≠ j → G i h = G j h) → G j k = true → G i k = true

structure Realized (G : Graph) (n : ℕ) (x : ℕ → Fin 3 → ℝ) : Prop where
  dist : ∀ i j, i < n → j < n → i ≠ j → 1 ≤ sqDist (x i) (x j)
  contact : ∀ i j, i < n → j < n → (G i j = true ↔ i ≠ j ∧ sqDist (x i) (x j) = 1)

end Ten

namespace Ten
open OMA.S_ten_equal_spheres_at_most_25_contacts

structure Pattern where
  k : ℕ
  edges : List (ℕ × ℕ)
  nonedges : List (ℕ × ℕ)
  small : List (ℕ × ℕ)
  tight : List (ℕ × ℕ)

def Blocked (p : Pattern) : Prop :=
  ∀ x : ℕ → Fin 3 → ℝ,
  (∀ i j, i < p.k → j < p.k → i ≠ j → 1 ≤ sqDist (x i) (x j)) →
  (∀ u ∈ p.edges, sqDist (x u.1) (x u.2) = 1) →
  (∀ u ∈ p.nonedges, sqDist (x u.1) (x u.2) ≠ 1) →
  (∀ u ∈ p.small, sqDist (x u.1) (x u.2) ≤ 8/3) →
  (∀ u ∈ p.tight, sqDist (x u.1) (x u.2) ≤ 2) → False

end Ten

open OMA.S_ten_equal_spheres_at_most_25_contacts
namespace Ten
theorem common3 {a b c d e : Fin 3 → ℝ}
    (hac : sqDist a c = 1) (had : sqDist a d = 1) (hae : sqDist a e = 1)
    (hbc : sqDist b c = 1) (hbd : sqDist b d = 1) (hbe : sqDist b e = 1)
    (hcd : 1 ≤ sqDist c d) (hce : 1 ≤ sqDist c e) (hde : 1 ≤ sqDist d e) :
    sqDist a b ≤ 8/3 := by
  have H : 0 ≤ ∑ i, (3*(a i+b i)-2*(c i+d i+e i))^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hEq : (∑ i, (3*(a i+b i)-2*(c i+d i+e i))^2) =
      6*(sqDist a c+sqDist a d+sqDist a e+sqDist b c+sqDist b d+sqDist b e)
        - 9*sqDist a b - 4*(sqDist c d + sqDist c e + sqDist d e) := by
    simp only [sqDist, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  linarith

def tdot (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i * y i

def minorT (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def gramT (a b c d e f g h i j : ℝ) : ℝ :=
  a*minorT e f g f h i g i j - b*minorT b f g c h i d i j +
  c*minorT b e g c f i d g j - d*minorT b e f c f h d g i

set_option maxHeartbeats 5000000 in
theorem gramZero (x y z w : Fin 3 → ℝ) :
    gramT (tdot x x) (tdot x y) (tdot x z) (tdot x w)
      (tdot y y) (tdot y z) (tdot y w) (tdot z z) (tdot z w) (tdot w w) = 0 := by
  simp only [gramT, minorT, tdot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  ring

private theorem dotSq (a b : Fin 3 → ℝ) :
    tdot (a-b) (a-b) = sqDist a b := by
  simp [tdot, sqDist, sq]

private theorem dotSplit (a b c : Fin 3 → ℝ) :
    tdot (a-c) (b-c) = (sqDist a c + sqDist b c - sqDist a b) / 2 := by
  simp only [tdot, sqDist, Pi.sub_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  ring

private theorem dotFour (a b c d : Fin 3 → ℝ) :
    tdot (a-b) (c-d) = (sqDist a d + sqDist b c - sqDist a c - sqDist b d) / 2 := by
  simp only [tdot, sqDist, Pi.sub_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  ring

private theorem flipSq (a b : Fin 3 → ℝ) : sqDist b a = sqDist a b := by
  simp only [sqDist]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def tetF (a b c d : ℝ) :=
  4*(a^2+b^2+c^2+d^2) - (a+b+c+d)^2 - 2*(a+b+c+d) - 5

private theorem tetId {a b c d y : Fin 3 → ℝ}
    (hab : sqDist a b = 1) (hac : sqDist a c = 1) (had : sqDist a d = 1)
    (hbc : sqDist b c = 1) (hbd : sqDist b d = 1) (hcd : sqDist c d = 1) :
    tetF (sqDist y a-1) (sqDist y b-1) (sqDist y c-1) (sqDist y d-1) = 0 := by
  have g := gramZero (y-a) (b-a) (c-a) (d-a)
  rw [dotSq, dotSq, dotSq, dotSq, dotSplit, dotSplit, dotSplit, dotSplit,
    dotSplit, dotSplit, flipSq a b, flipSq a c, flipSq a d, hab,hac,had,hbc,hbd,hcd] at g
  unfold gramT minorT at g
  unfold tetF
  linear_combination -16 * g

private theorem tetF_hi {a b c d : ℝ} (ha : 3/2 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ 5/3) (hb' : b ≤ 5/3) (hc' : c ≤ 5/3) (hd' : d ≤ 5/3) (h : tetF a b c d = 0) :
    a = 5/3 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have H : 0 ≤ 3*a - 5 + (3 - 2*a)*(b+c+d) := by
    unfold tetF at h
    nlinarith only [h, mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr ha'),
      mul_nonneg hb (sub_nonneg.mpr hb'), mul_nonneg hc (sub_nonneg.mpr hc'),
      mul_nonneg hd (sub_nonneg.mpr hd'), mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hc hd]
  have hbcd : b+c+d ≤ 0 := by
    by_contra! hgt
    linarith [mul_neg_of_neg_of_pos (show 3-2*a < 0 by linarith) hgt]
  have he : a = 5/3 := by
    rw [show b+c+d=0 by linarith] at H
    linarith
  exact ⟨he, by linarith, by linarith, by linarith⟩

private theorem tetF_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ 5/3) (hb' : b ≤ 5/3) (hc' : c ≤ 5/3) (hd' : d ≤ 5/3) (h : tetF a b c d = 0) :
    (a = 5/3 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 5/3 ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 5/3 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 5/3) := by
  by_cases ha1 : 3/2 < a
  · exact Or.inl (tetF_hi ha1 hb hc hd ha' hb' hc' hd' h)
  by_cases hb1 : 3/2 < b
  · obtain ⟨h1,h2,h3,h4⟩ := tetF_hi hb1 ha hc hd hb' ha' hc' hd'
      (show tetF b a c d = 0 by unfold tetF at *; linarith only [h])
    exact Or.inr (Or.inl ⟨h2,h1,h3,h4⟩)
  by_cases hc1 : 3/2 < c
  · obtain ⟨h1,h2,h3,h4⟩ := tetF_hi hc1 ha hb hd hc' ha' hb' hd'
      (show tetF c a b d = 0 by unfold tetF at *; linarith only [h])
    exact Or.inr (Or.inr (Or.inl ⟨h2,h3,h1,h4⟩))
  by_cases hd1 : 3/2 < d
  · obtain ⟨h1,h2,h3,h4⟩ := tetF_hi hd1 ha hb hc hd' ha' hb' hc'
      (show tetF d a b c = 0 by unfold tetF at *; linarith only [h])
    exact Or.inr (Or.inr (Or.inr ⟨h2,h3,h4,h1⟩))
  exfalso
  unfold tetF at h
  nlinarith only [h, mul_nonneg ha (sub_nonneg.mpr (le_of_not_gt ha1)),
    mul_nonneg hb (sub_nonneg.mpr (le_of_not_gt hb1)), mul_nonneg hc (sub_nonneg.mpr (le_of_not_gt hc1)),
    mul_nonneg hd (sub_nonneg.mpr (le_of_not_gt hd1)), sq_nonneg (a+b+c+d-2)]

theorem tetra {a b c d y : Fin 3 → ℝ}
    (hab : sqDist a b = 1) (hac : sqDist a c = 1) (had : sqDist a d = 1)
    (hbc : sqDist b c = 1) (hbd : sqDist b d = 1) (hcd : sqDist c d = 1)
    (ha : 1 ≤ sqDist y a) (hb : 1 ≤ sqDist y b) (hc : 1 ≤ sqDist y c) (hd : 1 ≤ sqDist y d)
    (ha' : sqDist y a ≤ 8/3) (hb' : sqDist y b ≤ 8/3) (hc' : sqDist y c ≤ 8/3)
    (hd' : sqDist y d ≤ 8/3) :
    (sqDist y a = 8/3 ∧ sqDist y b = 1 ∧ sqDist y c = 1 ∧ sqDist y d = 1) ∨
    (sqDist y a = 1 ∧ sqDist y b = 8/3 ∧ sqDist y c = 1 ∧ sqDist y d = 1) ∨
    (sqDist y a = 1 ∧ sqDist y b = 1 ∧ sqDist y c = 8/3 ∧ sqDist y d = 1) ∨
    (sqDist y a = 1 ∧ sqDist y b = 1 ∧ sqDist y c = 1 ∧ sqDist y d = 8/3) := by
  have h := tetF_bound (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
    (sub_nonneg.mpr hd) (by linarith) (by linarith) (by linarith) (by linarith)
    (tetId hab hac had hbc hbd hcd)
  simpa only [sub_eq_zero, sub_eq_iff_eq_add, zero_add, show (5:ℝ)/3+1=8/3 by norm_num] using h

private theorem gramTwo {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : x ≤ 8/3) (hy' : y ≤ 8/3) (hz' : z ≤ 8/3) :
    0 < x*y - ((x+y-z)/2)^2 := by
  by_cases h : x+y ≤ z
  · nlinarith only [hx, hy, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
     mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2/3 - (z-x-y) by linarith)]
  · nlinarith only [hx, hy, mul_nonneg (show 0 ≤ 5/3-(x-y) by linarith)
      (show 0 ≤ 5/3+(x-y) by linarith), mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ (x+y-1)+(x+y-z) by linarith)]

private theorem gramTri {a b c d e f : Fin 3 → ℝ}
    (hab : 1 ≤ sqDist a b) (hac : 1 ≤ sqDist a c) (hbc : 1 ≤ sqDist b c)
    (hde : 1 ≤ sqDist d e) (hdf : 1 ≤ sqDist d f) (hef : 1 ≤ sqDist e f)
    (had : sqDist a d = 1) (hae : sqDist a e = 1) (haf : sqDist a f = 1)
    (hbd : sqDist b d = 1) (hbe : sqDist b e = 1) (hbf : sqDist b f = 1)
    (hcd : sqDist c d = 1) (hce : sqDist c e = 1) (hcf : sqDist c f = 1) :
    0 < tdot (a-c) (a-c)*tdot (b-c) (b-c) - tdot (a-c) (b-c)^2 := by
  rw [dotSq, dotSq, dotSplit]
  exact gramTwo hac hbc hab (common3 had hae haf hcd hce hcf hde hdf hef)
    (common3 hbd hbe hbf hcd hce hcf hde hdf hef) (common3 had hae haf hbd hbe hbf hde hdf hef)

theorem noK33 {a b c d e f : Fin 3 → ℝ}
    (hab : 1 ≤ sqDist a b) (hac : 1 ≤ sqDist a c) (hbc : 1 ≤ sqDist b c)
    (hde : 1 ≤ sqDist d e) (hdf : 1 ≤ sqDist d f) (hef : 1 ≤ sqDist e f)
    (had : sqDist a d = 1) (hae : sqDist a e = 1) (haf : sqDist a f = 1)
    (hbd : sqDist b d = 1) (hbe : sqDist b e = 1) (hbf : sqDist b f = 1)
    (hcd : sqDist c d = 1) (hce : sqDist c e = 1) (hcf : sqDist c f = 1) :
    False := by
  have p := gramTri hab hac hbc hde hdf hef had hae haf hbd hbe hbf hcd hce hcf
  have q := gramTri hde hdf hef hab hac hbc
    ((flipSq a d).trans had) ((flipSq b d).trans hbd) ((flipSq c d).trans hcd)
    ((flipSq a e).trans hae) ((flipSq b e).trans hbe) ((flipSq c e).trans hce)
    ((flipSq a f).trans haf) ((flipSq b f).trans hbf) ((flipSq c f).trans hcf)
  have G := gramZero (a-c) (b-c) (d-f) (e-f)
  rw [dotFour a c d f, dotFour a c e f, dotFour b c d f, dotFour b c e f,
    had, hae, haf, hbd, hbe, hbf, hcd, hce, hcf] at G
  unfold gramT minorT at G
  linarith only [G, mul_pos p q]

end Ten

namespace Ten
open OMA.S_ten_equal_spheres_at_most_25_contacts

def patK33 : Pattern := ⟨6,[(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)],[],[],[]⟩
def patTetra : Pattern := ⟨5,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],[(0,4),(1,4)],
    [(0,4),(1,4),(2,4),(3,4)],[]⟩

theorem patK33_blocked : Blocked patK33 := by
  intro x hd he _ _ _
  exact noK33 (hd 0 1 (by decide) (by decide) (by decide))
    (hd 0 2 (by decide) (by decide) (by decide))
    (hd 1 2 (by decide) (by decide) (by decide))
    (hd 3 4 (by decide) (by decide) (by decide))
    (hd 3 5 (by decide) (by decide) (by decide))
    (hd 4 5 (by decide) (by decide) (by decide))
    (he (0,3) (by decide)) (he (0,4) (by decide)) (he (0,5) (by decide))
    (he (1,3) (by decide)) (he (1,4) (by decide)) (he (1,5) (by decide))
    (he (2,3) (by decide)) (he (2,4) (by decide)) (he (2,5) (by decide))

theorem patTetra_blocked : Blocked patTetra := by
  intro x hd he hn hs _
  have rev (i : ℕ) : sqDist (x 4) (x i) = sqDist (x i) (x 4) := by
    unfold sqDist
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hy := tetra (he (0,1) (by decide)) (he (0,2) (by decide))
    (he (0,3) (by decide)) (he (1,2) (by decide)) (he (1,3) (by decide)) (he (2,3) (by decide))
    (hd 4 0 (by decide) (by decide) (by decide))
    (hd 4 1 (by decide) (by decide) (by decide))
    (hd 4 2 (by decide) (by decide) (by decide))
    (hd 4 3 (by decide) (by decide) (by decide))
    ((rev 0).trans_le (hs (0,4) (by decide))) ((rev 1).trans_le (hs (1,4) (by decide)))
    ((rev 2).trans_le (hs (2,4) (by decide))) ((rev 3).trans_le (hs (3,4) (by decide)))
  rcases hy with h|h|h|h
  · exact hn (1,4) (by decide) ((rev 1).symm.trans h.2.1)
  · exact hn (0,4) (by decide) ((rev 0).symm.trans h.1)
  · exact hn (0,4) (by decide) ((rev 0).symm.trans h.1)
  · exact hn (0,4) (by decide) ((rev 0).symm.trans h.1)

end Ten

open OMA.S_ten_equal_spheres_at_most_25_contacts
namespace Ten

def cDot (u v : Fin 3 → ℝ) := ∑ i, u i * v i
def cDet (a b c : Fin 3 → ℝ) :=
  a 0 * (b 1 * c 2 - c 1 * b 2) - a 1 * (b 0*c 2 - c 0*b 2) +
  a 2 * (b 0*c 1 - c 0*b 1)
def arm (a b x : Fin 3 → ℝ) := fun i => 2*x i - a i - b i

lemma cDotH {a b x y : Fin 3 → ℝ} (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) :
    cDot (arm a b x) (arm a b y) = 4 - sqDist a b - 2*sqDist x y := by
  simp only [cDot, arm, sqDist, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at *
  linear_combination hax + hbx + hay + hby

lemma cDotN {a b x : Fin 3 → ℝ} (hax : sqDist a x = 1) (hbx : sqDist b x = 1) :
    cDot (a-b) (arm a b x) = 0 := by
  simp only [cDot, arm, sqDist, Pi.sub_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at *
  linear_combination hbx - hax

lemma cSelf (u : Fin 3 → ℝ) : sqDist u u = 0 := by simp [sqDist]

lemma cNormal (a b : Fin 3 → ℝ) : cDot (a-b) (a-b) = sqDist a b := by
  simp only [cDot, sqDist, Pi.sub_apply, sq]

set_option maxHeartbeats 1500000 in
lemma cDet_prod (n x y z : Fin 3 → ℝ) (hx : cDot n x = 0)
    (hy : cDot n y = 0) :
    cDet n x y * cDet n x z = cDot n n * (cDot x x * cDot y z - cDot x y * cDot x z) := by
  have h : cDet n x y * cDet n x z = cDot n n * (cDot x x * cDot y z - cDot x y * cDot x z)
    - cDot n x * (cDot n x * cDot y z - cDot x y * cDot n z) +
      cDot n y * (cDot n x * cDot x z - cDot x x * cDot n z) := by
    simp only [cDet, cDot, Fin.sum_univ_three]
    ring
  rw [h, hx, hy]
  ring

def sideD (a b x y : Fin 3 → ℝ) := cDet (a-b) (arm a b x) (arm a b y)

theorem side_prod {a b x y z : Fin 3 → ℝ} (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) (haz : sqDist a z = 1) (hbz : sqDist b z = 1) :
    sideD a b x y * sideD a b x z =
    sqDist a b * ((4-sqDist a b) * (4-sqDist a b-2*sqDist y z) -
      (4-sqDist a b-2*sqDist x y)*(4-sqDist a b-2*sqDist x z)) := by
  unfold sideD
  rw [cDet_prod _ _ _ _ (cDotN hax hbx) (cDotN hay hby), cNormal,
      cDotH hax hbx hax hbx, cSelf, cDotH hay hby haz hbz,
      cDotH hax hbx hay hby, cDotH hax hbx haz hbz]
  ring

theorem circleId {a b x y z : Fin 3 → ℝ} (hab : 1 ≤ sqDist a b)
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) (haz : sqDist a z = 1) (hbz : sqDist b z = 1)
    (hu : sqDist a b < 4) :
    let r := 4 - sqDist a b
    let u := sqDist x y
    let v := sqDist x z
    let w := sqDist y z
    r * (2*u*v+2*v*w+2*w*u-u^2-v^2-w^2) = 4*u*v*w := by
  have e := side_prod hax hbx hay hby haz hbz
  have f := side_prod hax hbx hay hby hay hby
  have g := side_prod hax hbx haz hbz haz hbz
  rw [cSelf] at f g
  dsimp only
  have h0 : 0 < sqDist a b := by linarith
  have h1 : 0 < 4-sqDist a b := by linarith
  have h2 : 0 < 4*sqDist a b ^ 2 * (4-sqDist a b) := by positivity
  apply mul_left_cancel₀ h2.ne'
  have h3 := congrArg₂ (fun t q : ℝ => t*q) f g
  have h4 := congrArg (fun t : ℝ => t^2) e
  linear_combination h4 - h3


lemma antipode {a b x y : Fin 3 → ℝ} (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) :
    sqDist a b + sqDist x y ≤ 4 := by
  have h : 0 ≤ ∑ i, (a i + b i - x i - y i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have k : (∑ i, (a i+b i-x i-y i)^2) = 4 - sqDist a b - sqDist x y := by
    simp only [sqDist, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at *
    linear_combination hax + hbx + hay + hby
  linarith

lemma neg_side {a b x y z : Fin 3 → ℝ} (hab : 2 < sqDist a b)
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1) (hay : sqDist a y = 1)
    (hby : sqDist b y = 1) (haz : sqDist a z = 1) (hbz : sqDist b z = 1)
    (hxy : 1 ≤ sqDist x y) (hxz : 1 ≤ sqDist x z) (hyz : 1 ≤ sqDist y z) :
    sideD a b x y * sideD a b x z < 0 := by
  rw [side_prod hax hbx hay hby haz hbz]
  have k : 0 < 4-sqDist a b := by linarith [antipode hax hbx hay hby]
  apply mul_neg_of_pos_of_neg (by linarith)
  apply sub_neg.mpr
  exact (mul_neg_of_pos_of_neg k (by linarith)).trans
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))

theorem common4 {a b c d e f : Fin 3 → ℝ} (hab : 1 ≤ sqDist a b)
    (hac : sqDist a c = 1) (had : sqDist a d = 1) (hae : sqDist a e = 1) (haf : sqDist a f = 1)
    (hbc : sqDist b c = 1) (hbd : sqDist b d = 1) (hbe : sqDist b e = 1) (hbf : sqDist b f = 1)
    (hcd : 1 ≤ sqDist c d) (hce : 1 ≤ sqDist c e) (hcf : 1 ≤ sqDist c f)
    (hde : 1 ≤ sqDist d e) (hdf : 1 ≤ sqDist d f) (hef : 1 ≤ sqDist e f) : sqDist a b ≤ 2 := by
  by_contra! h
  have h1 := neg_side h hac hbc had hbd hae hbe hcd hce hde
  have h2 := neg_side h hac hbc had hbd haf hbf hcd hcf hdf
  have h3 := neg_side h hac hbc hae hbe haf hbf hce hcf hef
  have hp := mul_pos_of_neg_of_neg h1 h2
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (sideD a b c d)) h3.le
  linarith only [hp,hn]
end Ten

open OMA.S_ten_equal_spheres_at_most_25_contacts
namespace Ten
lemma sqRev (a b : Fin 3 → ℝ) : sqDist a b = sqDist b a := by
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma hingeD {a b x y z : Fin 3 → ℝ} (hab : 1 ≤ sqDist a b)
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) (haz : sqDist a z = 1) (hbz : sqDist b z = 1)
    (hxy : sqDist x y = 1) (hyz : sqDist y z = 1) (hxz : 1 ≤ sqDist x z) :
    (4-sqDist a b) * sqDist x z = 4 * (3-sqDist a b) := by
  have h := circleId hab hax hbx hay hby haz hbz
    (by linarith [antipode hax hbx haz hbz])
  dsimp only at h
  rw [hxy,hyz] at h
  apply mul_left_cancel₀ (by linarith : sqDist x z ≠ 0)
  linear_combination -h

lemma hingeAux {a b x y z : Fin 3 → ℝ} (s : ℝ)
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) (haz : sqDist a z = 1) (hbz : sqDist b z = 1)
    (hxy : sqDist x y = 1) (hyz : sqDist y z = 1)
    (he : (4-s) * sqDist x z = 4 * (3-s)) (hs : sqDist a b = s) :
    ∀ i, (4-s)*(x i+z i) - (4-2*s)*y i - 2*(a i+b i) = 0 := by
  have h : (∑ i, ((4-s)*(x i+z i) - (4-2*s)*y i - 2*(a i+b i))^2) = 0 := by
    simp only [sqDist, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at *
    linear_combination
      (4-s)*(4-2*s)*hxy + (4-s)*(4-2*s)*hyz
      + 2*(4-s)*hax + 2*(4-s)*haz + 2*(4-s)*hbx + 2*(4-s)*hbz
      - 2*(4-2*s)*hay - 2*(4-2*s)*hby - 4*hs - (4-s)*he
  exact fun i => sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg _)).mp h i (Finset.mem_univ i))

lemma hinge {a b x y z : Fin 3 → ℝ} (hab : 1 ≤ sqDist a b)
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1) (haz : sqDist a z = 1) (hbz : sqDist b z = 1)
    (hxy : sqDist x y = 1) (hyz : sqDist y z = 1) (hxz : 1 ≤ sqDist x z)
    (t : Fin 3 → ℝ) :
    (4-sqDist a b)*(sqDist x t+sqDist z t) =
      (4-2*sqDist a b)*(1+sqDist y t)+2*(sqDist a t+sqDist b t) := by
  have E := hingeAux _ hax hbx hay hby haz hbz hxy hyz (hingeD hab hax hbx hay hby haz hbz hxy hyz hxz) rfl
  generalize sqDist a b = s at E ⊢
  have h0 := E 0
  have h1 := E 1
  have h2 := E 2
  simp only [sqDist, Fin.sum_univ_three] at hxy hyz hay hby ⊢
  linear_combination
    (4-s)*hxy + (4-s)*hyz - 2*hay - 2*hby
      + 2*(y 0-t 0)*h0 + 2*(y 1-t 1)*h1 + 2*(y 2-t 2)*h2
end Ten

namespace Ten
def patTri : Pattern := ⟨ 5 , [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] , [] , [] , [(0, 1)] ⟩
def patMiss : Pattern := ⟨ 6 , [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4)] , [(2, 5)] , [] , [(2, 4)] ⟩
def pat8x5 : Pattern := ⟨ 8 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)] , [(2, 5), (2, 6), (2, 7), (3, 4), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6)] , [(2, 5), (2, 6), (3, 4), (3, 7), (4, 7), (5, 6)] , [] ⟩
def pat9x52 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 5), (2, 8), (3, 4), (3, 5), (3, 8), (4, 6), (4, 7), (4, 8), (6, 7)] , [(1, 3), (1, 4), (1, 8), (2, 4), (2, 6), (2, 7), (3, 6), (3, 7), (4, 5), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)] , [(1, 3), (1, 4), (2, 4), (5, 8)] , [] ⟩
def pat9x73 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (1, 2), (1, 3), (1, 5), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8)] , [(0, 5), (0, 8), (1, 4), (1, 7), (2, 3), (2, 4), (2, 8), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7), (6, 8), (7, 8)] , [(0, 8), (1, 7), (2, 3), (2, 4), (3, 5)] , [(0, 5), (1, 4)] ⟩
def pat9x85 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (2, 4), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)] , [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 8), (2, 3), (2, 5), (2, 7), (3, 4), (3, 6), (4, 8), (5, 6), (7, 8)] , [(0, 6), (0, 8), (1, 5), (1, 8), (2, 3), (2, 5), (2, 7), (3, 4), (3, 6), (4, 8), (5, 6), (7, 8)] , [(0, 7), (1, 4)] ⟩
def pat9x88 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 6), (1, 8), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 7), (4, 8), (5, 6), (5, 7)] , [(0, 8), (1, 4), (1, 5), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (4, 6), (5, 8), (6, 7), (6, 8), (7, 8)] , [(1, 4), (1, 5), (2, 3), (2, 5), (3, 4)] , [(0, 8)] ⟩
def pat9x126 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (2, 4), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (7, 8)] , [(0, 8), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)] , [(2, 6), (3, 6), (4, 5)] , [(0, 8), (1, 7), (2, 3)] ⟩
def pat9x130 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (5, 7), (6, 8), (7, 8)] , [(1, 7), (1, 8), (2, 3), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7)] , [(1, 7), (1, 8), (2, 3), (4, 5), (4, 6)] , [] ⟩
def pat9x153 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (6, 8), (7, 8)] , [(1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7)] , [(1, 4), (2, 5), (2, 8), (3, 6), (3, 7)] , [] ⟩
def pat9x175 : Pattern := ⟨ 9 , [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 8)] , [(2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7)] , [(2, 5), (2, 6), (3, 4), (3, 7), (4, 8), (5, 8), (6, 7)] , [] ⟩
def pat10x10 : Pattern := ⟨ 10 , [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 8), (1, 9), (2, 3), (2, 6), (2, 8), (3, 7), (3, 9), (4, 5), (4, 7), (4, 8), (5, 6), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)] , [(0, 1), (0, 8), (0, 9), (1, 6), (1, 7), (2, 4), (2, 5), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 8), (4, 6), (4, 9), (5, 7), (5, 8), (6, 7), (8, 9)] , [(2, 4), (2, 5), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 8), (4, 6), (4, 9), (5, 7), (5, 8), (6, 7), (8, 9)] , [(0, 1), (0, 8), (0, 9), (1, 6), (1, 7)] ⟩
def pat10x12 : Pattern := ⟨ 10 , [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 8), (1, 9), (2, 3), (2, 6), (2, 8), (3, 7), (3, 9), (4, 5), (4, 7), (4, 9), (5, 6), (5, 8), (6, 7), (6, 8), (7, 9), (8, 9)] , [(0, 1), (0, 8), (0, 9), (1, 6), (1, 7), (2, 4), (2, 5), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 8), (4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)] , [(0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 6), (3, 8), (4, 6), (4, 8), (5, 7), (5, 9)] , [(0, 1), (2, 5), (3, 4)] ⟩
end Ten

open OMA.S_ten_equal_spheres_at_most_25_contacts
namespace Ten

set_option maxHeartbeats 3500000 in
theorem blockedPat8x5 : Blocked pat8x5 := by
  intro x hl he _hn _hs _ht
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e17 : sqDist (x 1) (x 7) = 1 := he (1,7) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e57 : sqDist (x 5) (x 7) = 1 := he (5,7) (by decide)
  have e67 : sqDist (x 6) (x 7) = 1 := he (6,7) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e46 : sqDist (x 4) (x 6) = 1 := he (4,6) (by decide)
  have h0 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e03 e13 e05 e15 e23 e35 (hl 2 5 (by decide) (by decide) (by decide))
  have h1 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e05 e15 e07 e17 e06 e16 e57 ((sqRev _ _).trans e67) (hl 5 6 (by decide) (by decide) (by decide))
  have h2 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e04 e14 e06 e16 e24 e46 (hl 2 6 (by decide) (by decide) (by decide)) (x 5)
  have h3 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e04 e14 e06 e16 e07 e17 e46 e67 (hl 4 7 (by decide) (by decide) (by decide)) (x 5)
  have r65 := sqRev (x 6) (x 5)
  have r75 := sqRev (x 7) (x 5)
  simp only [r65, r75, e01, e05, e15, e57] at h0 h1 h2 h3
  have bad : (0:ℝ) = -40 := by
    linear_combination - 9 * h0 - 5 * h1 + 9 * h2 + 6 * h3
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x52 : Blocked pat9x52 := by
  intro x hl he _hn _hs _ht
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e25 : sqDist (x 2) (x 5) = 1 := he (2,5) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e17 : sqDist (x 1) (x 7) = 1 := he (1,7) (by decide)
  have e08 : sqDist (x 0) (x 8) = 1 := he (0,8) (by decide)
  have e28 : sqDist (x 2) (x 8) = 1 := he (2,8) (by decide)
  have e38 : sqDist (x 3) (x 8) = 1 := he (3,8) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e34 : sqDist (x 3) (x 4) = 1 := he (3,4) (by decide)
  have e48 : sqDist (x 4) (x 8) = 1 := he (4,8) (by decide)
  have e46 : sqDist (x 4) (x 6) = 1 := he (4,6) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e67 : sqDist (x 6) (x 7) = 1 := he (6,7) (by decide)
  have h0 := hingeD (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e05 e25 e03 e23 e15 ((sqRev _ _).trans e35) (hl 1 3 (by decide) (by decide) (by decide))
  have h1 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e05 e25 e03 e23 e15 ((sqRev _ _).trans e35) (hl 1 3 (by decide) (by decide) (by decide)) (x 6)
  have h2 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e05 e25 e03 e23 e15 ((sqRev _ _).trans e35) (hl 1 3 (by decide) (by decide) (by decide)) (x 7)
  have h3 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e05 e25 e03 e23 e08 e28 ((sqRev _ _).trans e35) e38 (hl 5 8 (by decide) (by decide) (by decide)) (x 6)
  have h4 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e05 e25 e03 e23 e08 e28 ((sqRev _ _).trans e35) e38 (hl 5 8 (by decide) (by decide) (by decide)) (x 7)
  have h5 := hingeD (hl 0 3 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e23) e08 e38 e04 e34 e28 ((sqRev _ _).trans e48) (hl 2 4 (by decide) (by decide) (by decide))
  have h6 := hinge (hl 0 3 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e23) e08 e38 e04 e34 e28 ((sqRev _ _).trans e48) (hl 2 4 (by decide) (by decide) (by decide)) (x 6)
  have h7 := hinge (hl 0 3 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e23) e08 e38 e04 e34 e28 ((sqRev _ _).trans e48) (hl 2 4 (by decide) (by decide) (by decide)) (x 7)
  have h8 := hinge (hl 0 6 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e16) e07 e67 e04 ((sqRev _ _).trans e46) e17 ((sqRev _ _).trans e47) (hl 1 4 (by decide) (by decide) (by decide)) (x 2)
  have h9 := hinge (hl 0 6 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e16) e07 e67 e04 ((sqRev _ _).trans e46) e17 ((sqRev _ _).trans e47) (hl 1 4 (by decide) (by decide) (by decide)) (x 3)
  have r86 := sqRev (x 8) (x 6)
  have r87 := sqRev (x 8) (x 7)
  have r62 := sqRev (x 6) (x 2)
  have r72 := sqRev (x 7) (x 2)
  have r42 := sqRev (x 4) (x 2)
  have r63 := sqRev (x 6) (x 3)
  have r73 := sqRev (x 7) (x 3)
  have r43 := sqRev (x 4) (x 3)
  simp only [r86, r87, r62, r72, r42, r63, r73, r43, e02, e03, e06, e07, e12, e16, e17, e34, e46, e47] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have bad : (0:ℝ) = -70 := by
    linear_combination - 1 * h0 - 6 * h1 - 6 * h2 - 4 * h3 - 4 * h4 - 1 * h5 - 6 * h6 - 6 * h7 + 1 * h8 + 1 * h9
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x73 : Blocked pat9x73 := by
  intro x hl he _hn _hs ht
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e26 : sqDist (x 2) (x 6) = 1 := he (2,6) (by decide)
  have e36 : sqDist (x 3) (x 6) = 1 := he (3,6) (by decide)
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e34 : sqDist (x 3) (x 4) = 1 := he (3,4) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e25 : sqDist (x 2) (x 5) = 1 := he (2,5) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e57 : sqDist (x 5) (x 7) = 1 := he (5,7) (by decide)
  have e27 : sqDist (x 2) (x 7) = 1 := he (2,7) (by decide)
  have e45 : sqDist (x 4) (x 5) = 1 := he (4,5) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e18 : sqDist (x 1) (x 8) = 1 := he (1,8) (by decide)
  have e48 : sqDist (x 4) (x 8) = 1 := he (4,8) (by decide)
  have e38 : sqDist (x 3) (x 8) = 1 := he (3,8) (by decide)
  have e58 : sqDist (x 5) (x 8) = 1 := he (5,8) (by decide)
  have L05 := sub_nonneg.mpr (hl 0 5 (by decide) (by decide) (by decide))
  have T14 := sub_nonneg.mpr (show sqDist (x 1) (x 4) ≤ 2 from ht (1,4) (by decide))
  have T05 := sub_nonneg.mpr (show sqDist (x 0) (x 5) ≤ 2 from ht (0,5) (by decide))
  have L14 := sub_nonneg.mpr (hl 1 4 (by decide) (by decide) (by decide))
  have L46 := sub_nonneg.mpr (hl 4 6 (by decide) (by decide) (by decide))
  have L67 := sub_nonneg.mpr (hl 6 7 (by decide) (by decide) (by decide))
  have L56 := sub_nonneg.mpr (hl 5 6 (by decide) (by decide) (by decide))
  have L68 := sub_nonneg.mpr (hl 6 8 (by decide) (by decide) (by decide))
  have h0 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e06 e16 e03 e13 e26 ((sqRev _ _).trans e36) (hl 2 3 (by decide) (by decide) (by decide))
  have h1 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e06 e16 e03 e13 e26 ((sqRev _ _).trans e36) (hl 2 3 (by decide) (by decide) (by decide)) (x 4)
  have h2 := hinge (hl 0 5 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e15) e02 ((sqRev _ _).trans e25) e07 e57 e12 e27 (hl 1 7 (by decide) (by decide) (by decide)) (x 3)
  have h3 := hinge (hl 0 5 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e25) e07 e57 e04 ((sqRev _ _).trans e45) e27 ((sqRev _ _).trans e47) (hl 2 4 (by decide) (by decide) (by decide)) (x 3)
  have h4 := hinge (hl 0 5 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e25) e07 e57 e04 ((sqRev _ _).trans e45) e27 ((sqRev _ _).trans e47) (hl 2 4 (by decide) (by decide) (by decide)) (x 6)
  have h5 := hinge (hl 1 4 (by decide) (by decide) (by decide)) e13 ((sqRev _ _).trans e34) e18 e48 e15 e45 e38 ((sqRev _ _).trans e58) (hl 3 5 (by decide) (by decide) (by decide)) (x 6)
  have h6 := mul_nonneg L05 T14
  have h7 := mul_nonneg T05 L14
  have h8 := mul_nonneg L05 L46
  have h9 := mul_nonneg T05 L67
  have h10 := mul_nonneg L14 L56
  have h11 := mul_nonneg T14 L68
  have h12 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e06 e16 e03 e13 e26 ((sqRev _ _).trans e36) (hl 2 3 (by decide) (by decide) (by decide)) (x 7)
  have h13 := hingeD (hl 0 5 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e15) e02 ((sqRev _ _).trans e25) e07 e57 e12 e27 (hl 1 7 (by decide) (by decide) (by decide))
  have h14 := hinge (hl 0 5 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e15) e02 ((sqRev _ _).trans e25) e07 e57 e12 e27 (hl 1 7 (by decide) (by decide) (by decide)) (x 4)
  have h15 := hinge (hl 0 5 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e15) e02 ((sqRev _ _).trans e25) e07 e57 e12 e27 (hl 1 7 (by decide) (by decide) (by decide)) (x 6)
  have h16 := hingeD (hl 0 5 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e25) e07 e57 e04 ((sqRev _ _).trans e45) e27 ((sqRev _ _).trans e47) (hl 2 4 (by decide) (by decide) (by decide))
  have h17 := hinge (hl 0 5 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e25) e07 e57 e04 ((sqRev _ _).trans e45) e27 ((sqRev _ _).trans e47) (hl 2 4 (by decide) (by decide) (by decide)) (x 1)
  have h18 := hinge (hl 2 3 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e02) ((sqRev _ _).trans e03) e26 e36 ((sqRev _ _).trans e12) ((sqRev _ _).trans e13) e06 ((sqRev _ _).trans e16) (hl 0 1 (by decide) (by decide) (by decide)) (x 5)
  have h19 := hinge (hl 2 3 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e12) ((sqRev _ _).trans e13) ((sqRev _ _).trans e02) ((sqRev _ _).trans e03) e26 e36 ((sqRev _ _).trans e01) e06 (hl 1 6 (by decide) (by decide) (by decide)) (x 5)
  have r64 := sqRev (x 6) (x 4)
  have r53 := sqRev (x 5) (x 3)
  have r73 := sqRev (x 7) (x 3)
  have r43 := sqRev (x 4) (x 3)
  have r76 := sqRev (x 7) (x 6)
  have r86 := sqRev (x 8) (x 6)
  have r54 := sqRev (x 5) (x 4)
  have r74 := sqRev (x 7) (x 4)
  have r51 := sqRev (x 5) (x 1)
  have r21 := sqRev (x 2) (x 1)
  have r71 := sqRev (x 7) (x 1)
  have r41 := sqRev (x 4) (x 1)
  have r65 := sqRev (x 6) (x 5)
  simp only [r64, r53, r73, r43, r76, r86, r54, r74, r51, r21, r71, r41, r65, e01, e03, e04, e06, e07, e12, e13, e15, e16, e25, e26, e27, e34, e36, e45, e47] at h0 h1 h2 h3 h4 h5 h12 h13 h14 h15 h16 h17 h18 h19
  have bad : (0:ℝ) ≤ -54 := by
    linear_combination - 154 * h0 - 4 * h1 - 132 * h2 - 66 * h3 - 40 * h4 - 56 * h5 + 10 * h6 + 37 * h7 + 40 * h8 + 168 * h9 + 56 * h10 + 112 * h11 + 88 * h12 + 88 * h13 + 3 * h14 + 88 * h15 + 6 * h16 + 44 * h17 + 66 * h18 + 132 * h19
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x85 : Blocked pat9x85 := by
  intro x hl he _hn hs ht
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e17 : sqDist (x 1) (x 7) = 1 := he (1,7) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e37 : sqDist (x 3) (x 7) = 1 := he (3,7) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e57 : sqDist (x 5) (x 7) = 1 := he (5,7) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e38 : sqDist (x 3) (x 8) = 1 := he (3,8) (by decide)
  have e58 : sqDist (x 5) (x 8) = 1 := he (5,8) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e45 : sqDist (x 4) (x 5) = 1 := he (4,5) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e46 : sqDist (x 4) (x 6) = 1 := he (4,6) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e26 : sqDist (x 2) (x 6) = 1 := he (2,6) (by decide)
  have e28 : sqDist (x 2) (x 8) = 1 := he (2,8) (by decide)
  have e68 : sqDist (x 6) (x 8) = 1 := he (6,8) (by decide)
  have e67 : sqDist (x 6) (x 7) = 1 := he (6,7) (by decide)
  have L48 := sub_nonneg.mpr (hl 4 8 (by decide) (by decide) (by decide))
  have S06 := show 0 ≤ 8 - 3 * sqDist (x 0) (x 6) from by linarith only [show sqDist (x 0) (x 6) ≤ 8/3 from hs (0,6) (by decide)]
  have T14 := sub_nonneg.mpr (show sqDist (x 1) (x 4) ≤ 2 from ht (1,4) (by decide))
  have T07 := sub_nonneg.mpr (show sqDist (x 0) (x 7) ≤ 2 from ht (0,7) (by decide))
  have L14 := sub_nonneg.mpr (hl 1 4 (by decide) (by decide) (by decide))
  have L07 := sub_nonneg.mpr (hl 0 7 (by decide) (by decide) (by decide))
  have L18 := sub_nonneg.mpr (hl 1 8 (by decide) (by decide) (by decide))
  have S34 := show 0 ≤ 8 - 3 * sqDist (x 3) (x 4) from by linarith only [show sqDist (x 3) (x 4) ≤ 8/3 from hs (3,4) (by decide)]
  have L08 := sub_nonneg.mpr (hl 0 8 (by decide) (by decide) (by decide))
  have L78 := sub_nonneg.mpr (hl 7 8 (by decide) (by decide) (by decide))
  have h1 := hinge (hl 0 7 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e17) e03 ((sqRev _ _).trans e37) e05 ((sqRev _ _).trans e57) e13 e35 (hl 1 5 (by decide) (by decide) (by decide)) (x 8)
  have h2 := hinge (hl 0 7 (by decide) (by decide) (by decide)) e03 ((sqRev _ _).trans e37) e05 ((sqRev _ _).trans e57) e04 ((sqRev _ _).trans e47) e35 ((sqRev _ _).trans e45) (hl 3 4 (by decide) (by decide) (by decide)) (x 8)
  have h3 := hinge (hl 1 4 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e01) ((sqRev _ _).trans e04) e12 ((sqRev _ _).trans e24) e16 e46 e02 e26 (hl 0 6 (by decide) (by decide) (by decide)) (x 8)
  have h4 := hinge (hl 1 4 (by decide) (by decide) (by decide)) e12 ((sqRev _ _).trans e24) e16 e46 e17 e47 e26 e67 (hl 2 7 (by decide) (by decide) (by decide)) (x 8)
  have h5 := mul_nonneg S06 T14
  have h6 := mul_nonneg T07 L14
  have h7 := mul_nonneg L07 L18
  have h8 := mul_nonneg T07 S34
  have h9 := mul_nonneg L07 L48
  have h10 := mul_nonneg L08 L14
  have h11 := mul_nonneg L14 L78
  have h12 := hinge (hl 0 7 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e17) e03 ((sqRev _ _).trans e37) e05 ((sqRev _ _).trans e57) e13 e35 (hl 1 5 (by decide) (by decide) (by decide)) (x 4)
  have h13 := hinge (hl 1 4 (by decide) (by decide) (by decide)) e12 ((sqRev _ _).trans e24) e16 e46 e17 e47 e26 e67 (hl 2 7 (by decide) (by decide) (by decide)) (x 0)
  have r74 := sqRev (x 7) (x 4)
  have r54 := sqRev (x 5) (x 4)
  have r10 := sqRev (x 1) (x 0)
  have r40 := sqRev (x 4) (x 0)
  have r20 := sqRev (x 2) (x 0)
  have r60 := sqRev (x 6) (x 0)
  have r70 := sqRev (x 7) (x 0)
  simp only [r74, r54, r10, r40, r20, r60, r70, e01, e02, e04, e28, e38, e45, e47, e58, e68] at h1 h2 h3 h4 h12 h13
  have bad : (0:ℝ) ≤ -882 := by
    linear_combination 1617 * L48 - 616 * h1 - 77 * h2 - 462 * h3 - 462 * h4 + 276 * h5 + 441 * h6 + 616 * h7 + 18 * h8 + 77 * h9 + 462 * h10 + 462 * h11 + 27 * h12 + 414 * h13
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x88 : Blocked pat9x88 := by
  intro x hl he _hn hs ht
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e36 : sqDist (x 3) (x 6) = 1 := he (3,6) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e56 : sqDist (x 5) (x 6) = 1 := he (5,6) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e45 : sqDist (x 4) (x 5) = 1 := he (4,5) (by decide)
  have e27 : sqDist (x 2) (x 7) = 1 := he (2,7) (by decide)
  have e57 : sqDist (x 5) (x 7) = 1 := he (5,7) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e28 : sqDist (x 2) (x 8) = 1 := he (2,8) (by decide)
  have e18 : sqDist (x 1) (x 8) = 1 := he (1,8) (by decide)
  have e38 : sqDist (x 3) (x 8) = 1 := he (3,8) (by decide)
  have T08 := sub_nonneg.mpr (show sqDist (x 0) (x 8) ≤ 2 from ht (0,8) (by decide))
  have S25 := show 0 ≤ 8 - 3 * sqDist (x 2) (x 5) from by linarith only [show sqDist (x 2) (x 5) ≤ 8/3 from hs (2,5) (by decide)]
  have L46 := sub_nonneg.mpr (hl 4 6 (by decide) (by decide) (by decide))
  have L67 := sub_nonneg.mpr (hl 6 7 (by decide) (by decide) (by decide))
  have S23 := show 0 ≤ 8 - 3 * sqDist (x 2) (x 3) from by linarith only [show sqDist (x 2) (x 3) ≤ 8/3 from hs (2,3) (by decide)]
  have h4 := hinge (hl 0 3 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e13) e06 e36 e05 e35 e16 ((sqRev _ _).trans e56) (hl 1 5 (by decide) (by decide) (by decide)) (x 2)
  have h5 := hinge (hl 0 4 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e24) e07 e47 e05 e45 e27 ((sqRev _ _).trans e57) (hl 2 5 (by decide) (by decide) (by decide)) (x 6)
  have h6 := hingeD (hl 0 8 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e28) e01 ((sqRev _ _).trans e18) e03 ((sqRev _ _).trans e38) ((sqRev _ _).trans e12) e13 (hl 2 3 (by decide) (by decide) (by decide))
  have h7 := mul_nonneg T08 S23
  have r32 := sqRev (x 3) (x 2)
  have r62 := sqRev (x 6) (x 2)
  have r52 := sqRev (x 5) (x 2)
  have r76 := sqRev (x 7) (x 6)
  simp only [r32, r62, r52, r76, e02, e03, e04, e06, e12, e56] at h4 h5 h6
  have bad : (0:ℝ) ≤ -1 := by
    linear_combination 4 * T08 + 3 * S25 + 4 * L46 + 4 * L67 - 3 * h4 - 2 * h5 - 3 * h6 + 1 * h7
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x126 : Blocked pat9x126 := by
  intro x hl he _hn _hs _ht
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e56 : sqDist (x 5) (x 6) = 1 := he (5,6) (by decide)
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e28 : sqDist (x 2) (x 8) = 1 := he (2,8) (by decide)
  have e18 : sqDist (x 1) (x 8) = 1 := he (1,8) (by decide)
  have e38 : sqDist (x 3) (x 8) = 1 := he (3,8) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e27 : sqDist (x 2) (x 7) = 1 := he (2,7) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e37 : sqDist (x 3) (x 7) = 1 := he (3,7) (by decide)
  have e78 : sqDist (x 7) (x 8) = 1 := he (7,8) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e46 : sqDist (x 4) (x 6) = 1 := he (4,6) (by decide)
  have h0 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e03 e13 e05 e15 e06 e16 e35 e56 (hl 3 6 (by decide) (by decide) (by decide))
  have h1 := hingeD (hl 0 8 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e28) e01 ((sqRev _ _).trans e18) e03 ((sqRev _ _).trans e38) ((sqRev _ _).trans e12) e13 (hl 2 3 (by decide) (by decide) (by decide))
  have h2 := hingeD (hl 1 7 (by decide) (by decide) (by decide)) e12 ((sqRev _ _).trans e27) ((sqRev _ _).trans e01) ((sqRev _ _).trans e07) e13 ((sqRev _ _).trans e37) ((sqRev _ _).trans e02) e03 (hl 2 3 (by decide) (by decide) (by decide))
  have h3 := hinge (hl 2 3 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e02) ((sqRev _ _).trans e03) ((sqRev _ _).trans e12) ((sqRev _ _).trans e13) e28 e38 e01 e18 (hl 0 8 (by decide) (by decide) (by decide)) (x 7)
  have h4 := hinge (hl 2 3 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e12) ((sqRev _ _).trans e13) ((sqRev _ _).trans e02) ((sqRev _ _).trans e03) e27 e37 ((sqRev _ _).trans e01) e07 (hl 1 7 (by decide) (by decide) (by decide)) (x 8)
  have h5 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e04 e14 e06 e16 e24 e46 (hl 2 6 (by decide) (by decide) (by decide)) (x 3)
  have h6 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e04 e14 e06 e16 e05 e15 e46 ((sqRev _ _).trans e56) (hl 4 5 (by decide) (by decide) (by decide)) (x 3)
  have h7 := hingeD (hl 0 8 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e18) e02 ((sqRev _ _).trans e28) e07 ((sqRev _ _).trans e78) e12 e27 (hl 1 7 (by decide) (by decide) (by decide))
  have h8 := hinge (hl 1 7 (by decide) (by decide) (by decide)) e12 ((sqRev _ _).trans e27) ((sqRev _ _).trans e01) ((sqRev _ _).trans e07) e13 ((sqRev _ _).trans e37) ((sqRev _ _).trans e02) e03 (hl 2 3 (by decide) (by decide) (by decide)) (x 8)
  have r87 := sqRev (x 8) (x 7)
  have r43 := sqRev (x 4) (x 3)
  have r63 := sqRev (x 6) (x 3)
  have r53 := sqRev (x 5) (x 3)
  simp only [r87, r43, r63, r53, e01, e03, e07, e13, e18, e27, e28, e35, e37, e38, e78] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have bad : (0:ℝ) = -176 := by
    linear_combination - 40 * h0 - 18 * h1 - 36 * h2 - 18 * h3 - 9 * h4 + 72 * h5 + 48 * h6 + 18 * h7 + 9 * h8
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x130 : Blocked pat9x130 := by
  intro x hl he _hn _hs _ht
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e34 : sqDist (x 3) (x 4) = 1 := he (3,4) (by decide)
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e27 : sqDist (x 2) (x 7) = 1 := he (2,7) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e25 : sqDist (x 2) (x 5) = 1 := he (2,5) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e36 : sqDist (x 3) (x 6) = 1 := he (3,6) (by decide)
  have e57 : sqDist (x 5) (x 7) = 1 := he (5,7) (by decide)
  have e08 : sqDist (x 0) (x 8) = 1 := he (0,8) (by decide)
  have e38 : sqDist (x 3) (x 8) = 1 := he (3,8) (by decide)
  have e68 : sqDist (x 6) (x 8) = 1 := he (6,8) (by decide)
  have e78 : sqDist (x 7) (x 8) = 1 := he (7,8) (by decide)
  have h0 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e04 e14 e03 e13 e24 ((sqRev _ _).trans e34) (hl 2 3 (by decide) (by decide) (by decide))
  have h1 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e04 e14 e03 e13 e24 ((sqRev _ _).trans e34) (hl 2 3 (by decide) (by decide) (by decide)) (x 7)
  have h2 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e04 e14 e02 e12 e05 e15 ((sqRev _ _).trans e24) e25 (hl 4 5 (by decide) (by decide) (by decide)) (x 3)
  have h3 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e04 e14 e03 e13 e06 e16 ((sqRev _ _).trans e34) e36 (hl 4 6 (by decide) (by decide) (by decide)) (x 7)
  have h4 := hingeD (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e05 e25 e07 e27 e15 e57 (hl 1 7 (by decide) (by decide) (by decide))
  have h5 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e05 e25 e07 e27 e15 e57 (hl 1 7 (by decide) (by decide) (by decide)) (x 3)
  have h6 := hinge (hl 0 3 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e13) e06 e36 e08 e38 e16 e68 (hl 1 8 (by decide) (by decide) (by decide)) (x 7)
  have r43 := sqRev (x 4) (x 3)
  have r53 := sqRev (x 5) (x 3)
  have r73 := sqRev (x 7) (x 3)
  have r87 := sqRev (x 8) (x 7)
  simp only [r43, r53, r73, r87, e01, e02, e03, e07, e13, e27, e34, e78] at h0 h1 h2 h3 h4 h5 h6
  have bad : (0:ℝ) = -557 := by
    linear_combination - 10 * h0 - 81 * h1 - 6 * h2 - 54 * h3 - 9 * h4 - 9 * h5 - 81 * h6
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x153 : Blocked pat9x153 := by
  intro x hl he _hn _hs _ht
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e08 : sqDist (x 0) (x 8) = 1 := he (0,8) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e56 : sqDist (x 5) (x 6) = 1 := he (5,6) (by decide)
  have e68 : sqDist (x 6) (x 8) = 1 := he (6,8) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e34 : sqDist (x 3) (x 4) = 1 := he (3,4) (by decide)
  have e48 : sqDist (x 4) (x 8) = 1 := he (4,8) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e27 : sqDist (x 2) (x 7) = 1 := he (2,7) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e78 : sqDist (x 7) (x 8) = 1 := he (7,8) (by decide)
  have h0 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e02 e12 e03 e13 e05 e15 e23 e35 (hl 2 5 (by decide) (by decide) (by decide)) (x 8)
  have h1 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e03 e13 e05 e15 e06 e16 e35 e56 (hl 3 6 (by decide) (by decide) (by decide)) (x 8)
  have h2 := hingeD (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e03 e23 e04 e24 e13 e34 (hl 1 4 (by decide) (by decide) (by decide))
  have h3 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e03 e23 e04 e24 e13 e34 (hl 1 4 (by decide) (by decide) (by decide)) (x 8)
  have h4 := hinge (hl 0 2 (by decide) (by decide) (by decide)) e01 ((sqRev _ _).trans e12) e03 e23 e04 e24 e13 e34 (hl 1 4 (by decide) (by decide) (by decide)) (x 7)
  have h5 := hingeD (hl 0 2 (by decide) (by decide) (by decide)) e03 e23 e04 e24 e07 e27 e34 e47 (hl 3 7 (by decide) (by decide) (by decide))
  have h6 := hinge (hl 0 4 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e24) e07 e47 e08 e48 e27 e78 (hl 2 8 (by decide) (by decide) (by decide)) (x 1)
  have h7 := hinge (hl 0 4 (by decide) (by decide) (by decide)) e02 ((sqRev _ _).trans e24) e07 e47 e08 e48 e27 e78 (hl 2 8 (by decide) (by decide) (by decide)) (x 3)
  have r41 := sqRev (x 4) (x 1)
  have r21 := sqRev (x 2) (x 1)
  have r71 := sqRev (x 7) (x 1)
  have r81 := sqRev (x 8) (x 1)
  have r43 := sqRev (x 4) (x 3)
  have r73 := sqRev (x 7) (x 3)
  have r83 := sqRev (x 8) (x 3)
  simp only [r41, r21, r71, r81, r43, r73, r83, e01, e02, e03, e04, e07, e08, e12, e23, e27, e34, e47, e48, e68] at h0 h1 h2 h3 h4 h5 h6 h7
  have bad : (0:ℝ) = -560 := by
    linear_combination - 54 * h0 - 81 * h1 - 6 * h2 - 81 * h3 - 6 * h4 - 10 * h5 - 9 * h6 - 9 * h7
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat9x175 : Blocked pat9x175 := by
  intro x hl he _hn _hs _ht
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e24 : sqDist (x 2) (x 4) = 1 := he (2,4) (by decide)
  have e01 : sqDist (x 0) (x 1) = 1 := he (0,1) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e16 : sqDist (x 1) (x 6) = 1 := he (1,6) (by decide)
  have e08 : sqDist (x 0) (x 8) = 1 := he (0,8) (by decide)
  have e18 : sqDist (x 1) (x 8) = 1 := he (1,8) (by decide)
  have e46 : sqDist (x 4) (x 6) = 1 := he (4,6) (by decide)
  have e68 : sqDist (x 6) (x 8) = 1 := he (6,8) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e17 : sqDist (x 1) (x 7) = 1 := he (1,7) (by decide)
  have e78 : sqDist (x 7) (x 8) = 1 := he (7,8) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e35 : sqDist (x 3) (x 5) = 1 := he (3,5) (by decide)
  have e57 : sqDist (x 5) (x 7) = 1 := he (5,7) (by decide)
  have h0 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e03 e13 e02 e12 e04 e14 ((sqRev _ _).trans e23) e24 (hl 3 4 (by decide) (by decide) (by decide))
  have h1 := hingeD (hl 0 1 (by decide) (by decide) (by decide)) e04 e14 e06 e16 e08 e18 e46 e68 (hl 4 8 (by decide) (by decide) (by decide))
  have h2 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e06 e16 e08 e18 e07 e17 e68 ((sqRev _ _).trans e78) (hl 6 7 (by decide) (by decide) (by decide)) (x 4)
  have h3 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e03 e13 e05 e15 e07 e17 e35 e57 (hl 3 7 (by decide) (by decide) (by decide)) (x 4)
  have h4 := hinge (hl 0 1 (by decide) (by decide) (by decide)) e05 e15 e07 e17 e08 e18 e57 e78 (hl 5 8 (by decide) (by decide) (by decide)) (x 4)
  have r64 := sqRev (x 6) (x 4)
  have r84 := sqRev (x 8) (x 4)
  have r74 := sqRev (x 7) (x 4)
  have r54 := sqRev (x 5) (x 4)
  simp only [r64, r84, r74, r54, e01, e04, e14, e46] at h0 h1 h2 h3 h4
  have bad : (0:ℝ) = -215 := by
    linear_combination - 27 * h0 - 28 * h1 - 15 * h2 + 27 * h3 + 18 * h4
  norm_num at bad

set_option maxHeartbeats 3500000 in
theorem blockedPat10x12 : Blocked pat10x12 := by
  intro x hl he _hn hs ht
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e26 : sqDist (x 2) (x 6) = 1 := he (2,6) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e56 : sqDist (x 5) (x 6) = 1 := he (5,6) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e37 : sqDist (x 3) (x 7) = 1 := he (3,7) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e28 : sqDist (x 2) (x 8) = 1 := he (2,8) (by decide)
  have e58 : sqDist (x 5) (x 8) = 1 := he (5,8) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have e68 : sqDist (x 6) (x 8) = 1 := he (6,8) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have e67 : sqDist (x 6) (x 7) = 1 := he (6,7) (by decide)
  have e18 : sqDist (x 1) (x 8) = 1 := he (1,8) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e39 : sqDist (x 3) (x 9) = 1 := he (3,9) (by decide)
  have e49 : sqDist (x 4) (x 9) = 1 := he (4,9) (by decide)
  have e79 : sqDist (x 7) (x 9) = 1 := he (7,9) (by decide)
  have e19 : sqDist (x 1) (x 9) = 1 := he (1,9) (by decide)
  have e45 : sqDist (x 4) (x 5) = 1 := he (4,5) (by decide)
  have e89 : sqDist (x 8) (x 9) = 1 := he (8,9) (by decide)
  have T25 := sub_nonneg.mpr (show sqDist (x 2) (x 5) ≤ 2 from ht (2,5) (by decide))
  have T34 := sub_nonneg.mpr (show sqDist (x 3) (x 4) ≤ 2 from ht (3,4) (by decide))
  have S16 := show 0 ≤ 8 - 3 * sqDist (x 1) (x 6) from by linarith only [show sqDist (x 1) (x 6) ≤ 8/3 from hs (1,6) (by decide)]
  have S17 := show 0 ≤ 8 - 3 * sqDist (x 1) (x 7) from by linarith only [show sqDist (x 1) (x 7) ≤ 8/3 from hs (1,7) (by decide)]
  have S27 := show 0 ≤ 8 - 3 * sqDist (x 2) (x 7) from by linarith only [show sqDist (x 2) (x 7) ≤ 8/3 from hs (2,7) (by decide)]
  have S36 := show 0 ≤ 8 - 3 * sqDist (x 3) (x 6) from by linarith only [show sqDist (x 3) (x 6) ≤ 8/3 from hs (3,6) (by decide)]
  have S46 := show 0 ≤ 8 - 3 * sqDist (x 4) (x 6) from by linarith only [show sqDist (x 4) (x 6) ≤ 8/3 from hs (4,6) (by decide)]
  have S57 := show 0 ≤ 8 - 3 * sqDist (x 5) (x 7) from by linarith only [show sqDist (x 5) (x 7) ≤ 8/3 from hs (5,7) (by decide)]
  have h2 := sub_nonneg.mpr (antipode e12 ((sqRev _ _).trans e26) e15 ((sqRev _ _).trans e56))
  have h3 := sub_nonneg.mpr (antipode e13 ((sqRev _ _).trans e37) e14 ((sqRev _ _).trans e47))
  have h4 := hinge (hl 2 5 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e02) ((sqRev _ _).trans e05) e26 e56 e28 e58 e06 e68 (hl 0 8 (by decide) (by decide) (by decide)) (x 7)
  have h5 := hinge (hl 2 5 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e12) ((sqRev _ _).trans e15) e28 e58 e26 e56 e18 ((sqRev _ _).trans e68) (hl 1 6 (by decide) (by decide) (by decide)) (x 7)
  have h6 := hingeD (hl 2 7 (by decide) (by decide) (by decide)) e23 ((sqRev _ _).trans e37) ((sqRev _ _).trans e02) ((sqRev _ _).trans e07) e26 ((sqRev _ _).trans e67) ((sqRev _ _).trans e03) e06 (hl 3 6 (by decide) (by decide) (by decide))
  have h7 := hinge (hl 3 4 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e03) ((sqRev _ _).trans e04) e37 e47 e39 e49 e07 e79 (hl 0 9 (by decide) (by decide) (by decide)) (x 6)
  have h8 := hinge (hl 3 4 (by decide) (by decide) (by decide)) ((sqRev _ _).trans e13) ((sqRev _ _).trans e14) e39 e49 e37 e47 e19 ((sqRev _ _).trans e79) (hl 1 7 (by decide) (by decide) (by decide)) (x 6)
  have h9 := hingeD (hl 4 6 (by decide) (by decide) (by decide)) e45 ((sqRev _ _).trans e56) ((sqRev _ _).trans e04) ((sqRev _ _).trans e06) e47 e67 ((sqRev _ _).trans e05) e07 (hl 5 7 (by decide) (by decide) (by decide))
  have h10 := sub_nonneg.mpr (antipode e67 ((sqRev _ _).trans e79) e68 ((sqRev _ _).trans e89))
  have h11 := mul_nonneg S16 T34
  have h12 := mul_nonneg S17 T25
  have h13 := mul_nonneg S27 S36
  have h14 := mul_nonneg S46 S57
  have r87 := sqRev (x 8) (x 7)
  have r76 := sqRev (x 7) (x 6)
  have r96 := sqRev (x 9) (x 6)
  simp only [r87, r76, r96, e06, e07, e67] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  have bad : (0:ℝ) ≤ -48 := by
    linear_combination 14 * T25 + 14 * T34 + 12 * h2 + 12 * h3 - 12 * h4 - 6 * h5 - 27 * h6 - 12 * h7 - 6 * h8 - 27 * h9 + 24 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 3 * h14
  norm_num at bad
set_option maxHeartbeats 450000 in
theorem blockedPatTri : Blocked patTri := by
  intro x hl he _ _ ht
  have h := hingeD (hl 0 1 (by decide) (by decide) (by decide))
    (show sqDist (x 0) (x 2) = 1 from he (0,2) (by decide))
    (show sqDist (x 1) (x 2) = 1 from he (1,2) (by decide))
    (show sqDist (x 0) (x 3) = 1 from he (0,3) (by decide))
    (show sqDist (x 1) (x 3) = 1 from he (1,3) (by decide))
    (show sqDist (x 0) (x 4) = 1 from he (0,4) (by decide))
    (show sqDist (x 1) (x 4) = 1 from he (1,4) (by decide))
    (he (2,3) (by decide)) (he (3,4) (by decide))
    (hl 2 4 (by decide) (by decide) (by decide))
  rw [show sqDist (x 2) (x 4) = 1 from he (2,4) (by decide)] at h
  linarith only [h,show sqDist (x 0) (x 1) ≤ 2 from ht (0,1) (by decide)]

set_option maxHeartbeats 600000 in
theorem blockedPatMiss : Blocked patMiss := by
  intro x hl he hn _ ht
  have hp (i j : ℕ) (hi : i<6) (hj : j<6) (hij : i≠j) := hl i j hi hj hij
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e34 : sqDist (x 3) (x 4) = 1 := he (3,4) (by decide)
  have h01 := hp 0 1 (by decide) (by decide) (by decide)
  have h24 := hp 2 4 (by decide) (by decide) (by decide)
  have h25 := hp 2 5 (by decide) (by decide) (by decide)
  have h45 := hp 4 5 (by decide) (by decide) (by decide)
  have ht01 := common4 h01 e02 e03 e04 e05 e12 e13 e14 e15
    e23.ge h24 h25 e34.ge (hp 3 5 (by decide) (by decide) (by decide)) h45
  have ht24 : sqDist (x 2) (x 4) ≤ 2 := ht (2,4) (by decide)
  have hv := hingeD h01 e02 e12 e03 e13 e04 e14 e23 e34 h24
  have hu : sqDist (x 0) (x 1) = 2 := by
    nlinarith only [hv,ht01,ht24,mul_nonneg (sub_nonneg.mpr ht01) (sub_nonneg.mpr ht24)]
  have hw := hinge h01 e02 e12 e03 e13 e04 e14 e23 e34 h24 (x 5)
  rw [hu,e05,e15] at hw
  apply hn (2,5) (by decide)
  change sqDist (x 2) (x 5) = 1
  linarith only [hw,h25,h45]
end Ten

open OMA.S_ten_equal_spheres_at_most_25_contacts
namespace Ten

lemma cross_ineq {s w v : ℝ} (hs : 1<s) (hs' : s≤2) (hw : 1≤w) (hw' : w≤2)
    (h : (4-v)*(2*s+2*w+2*w*s-1-s^2-w^2)=4*s*w) (hv : v<4) :
    3-s < v := by
  let q := 2*s+2*w+2*w*s-1-s^2-w^2
  have hq : 0 < q := pos_of_mul_pos_right (show 0 < (4-v)*q by
    rw [show (4-v)*q = _ from h]
    have ha : 0 < s := by linarith
    have hb : 0 < w := by linarith
    positivity)
      (by linarith : 0 ≤ 4-v)
  have h1 : 0 < s^2*(3-s) := mul_pos (by nlinarith) (by linarith)
  have h2 : 0 < (s-1)*(-s^2+4*s+1) := mul_pos (by linarith) (by nlinarith)
  have h3 : 0 < (2-w)*(s^2*(3-s)) + (w-1)*((s-1)*(-s^2+4*s+1)) := by
    rcases lt_or_eq_of_le hw' with ha|ha
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg (by linarith) h2.le)
    · subst w; linarith
  have h4 := mul_nonneg (mul_nonneg (by linarith : 0≤1+s) (by linarith : 0≤w-1)) (by linarith : 0≤2-w)
  apply lt_of_mul_lt_mul_right _ hq.le
  unfold q
  linarith only [h,h3,h4]

lemma cross_geo {a b x y z : Fin 3 → ℝ}
    (hxy : 1 ≤ sqDist x y) (hxy' : sqDist x y ≤ 8/3)
    (hax : sqDist x a = 1) (hbx : sqDist x b = 1)
    (hay : sqDist y a = 1) (hby : sqDist y b = 1)
    (hxz : sqDist x z = 1) (hyz : sqDist y z = 1)
    (hs : 1 < sqDist a b) (hs' : sqDist a b ≤ 2) (haz : sqDist a z = 1)
    (hbz : 1 ≤ sqDist b z) (hbz' : sqDist b z ≤ 2) :
    3-sqDist a b < sqDist x y := by
  have h := circleId hxy hax hay hbx hby hxz hyz (by linarith)
  dsimp only at h
  rw [haz] at h
  exact cross_ineq hs hs' hbz hbz' (by linear_combination h) (by linarith)

lemma chord_ineq {d s t : ℝ} (hd : 2≤d)
    (hs : d-1<s) (_hs' : s≤d) (ht : d-1<t) (_ht' : t≤d)
    (h : d*(2*s+2*s*t+2*t-1-s^2-t^2) = 4*s*t) : 2*d-1<s+t := by
  by_contra! hz
  have ha : 0 < d-s := by linarith
  have hb : 0 < d-t := by linarith
  have ha' : 0 < (d-s)*(1-(d-s)) := mul_pos ha (by linarith)
  have hb' : 0 < (d-t)*(1-(d-t)) := mul_pos hb (by linarith)
  have hp : 0 < 2*(d-s)+2*(d-t)-1-(d-s)^2-(d-t)^2 := by linarith only [ha',hb',hz]
  have hu := mul_pos (by linarith : 0<d) hp
  have hv := mul_nonneg (by linarith : 0≤2*d-4) (mul_nonneg ha.le hb.le)
  linarith only [h,hu,hv]

lemma chord_geo {a b x y z : Fin 3 → ℝ}
    (hab : 1 ≤ sqDist a b) (hab' : sqDist a b ≤ 2)
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1)
    (haz : sqDist a z = 1) (hbz : sqDist b z = 1)
    (hxy : sqDist x y = 1)
    (hxz : 3-sqDist a b < sqDist x z) (hyz : 3-sqDist a b < sqDist y z) :
    2*(4-sqDist a b)-1 < sqDist x z + sqDist y z := by
  have h := circleId hab hax hbx hay hby haz hbz (by linarith)
  dsimp only at h
  rw [hxy] at h
  apply chord_ineq (by linarith) (by linarith) (by linarith [antipode hax hbx haz hbz])
    (by linarith) (by linarith [antipode hay hby haz hbz])
  linear_combination h

set_option maxHeartbeats 500000 in
lemma four_sum {a b x y z w : Fin 3 → ℝ}
    (hax : sqDist a x = 1) (hbx : sqDist b x = 1)
    (hay : sqDist a y = 1) (hby : sqDist b y = 1)
    (haz : sqDist a z = 1) (hbz : sqDist b z = 1) (haw : sqDist a w = 1) (hbw : sqDist b w = 1)
    (hxy : sqDist x y = 1) (hzw : sqDist z w = 1) :
    sqDist x z + sqDist y z + sqDist x w + sqDist y w ≤ 4 * (4-sqDist a b) - 2 := by
  have hp : 0 ≤ ∑ i, (x i+y i+z i+w i-2*(a i+b i))^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (∑ i, (x i+y i+z i+w i-2*(a i+b i))^2) =
      4*(4 - sqDist a b) - 2 - (sqDist x z + sqDist y z + sqDist x w + sqDist y w) := by
    simp only [sqDist, Fin.sum_univ_three] at *
    linear_combination 2*hax + 2*hbx + 2*hay + 2*hby + 2*haz + 2*hbz + 2*haw + 2*hbw - hxy - hzw
  linarith only [hp,he]

set_option maxHeartbeats 1200000 in
theorem blockedPat10x10 : Blocked pat10x10 := by
  intro x hl he hn hs ht
  have s24 : sqDist (x 2) (x 4) ≤ 8/3 := hs (2,4) (by decide)
  have e12 : sqDist (x 1) (x 2) = 1 := he (1,2) (by decide)
  have e02 : sqDist (x 0) (x 2) = 1 := he (0,2) (by decide)
  have e14 : sqDist (x 1) (x 4) = 1 := he (1,4) (by decide)
  have e04 : sqDist (x 0) (x 4) = 1 := he (0,4) (by decide)
  have e28 : sqDist (x 2) (x 8) = 1 := he (2,8) (by decide)
  have e48 : sqDist (x 4) (x 8) = 1 := he (4,8) (by decide)
  have e18 : sqDist (x 1) (x 8) = 1 := he (1,8) (by decide)
  have t08 : sqDist (x 0) (x 8) ≤ 2 := ht (0,8) (by decide)
  have s25 : sqDist (x 2) (x 5) ≤ 8/3 := hs (2,5) (by decide)
  have e05 : sqDist (x 0) (x 5) = 1 := he (0,5) (by decide)
  have e15 : sqDist (x 1) (x 5) = 1 := he (1,5) (by decide)
  have e26 : sqDist (x 2) (x 6) = 1 := he (2,6) (by decide)
  have e56 : sqDist (x 5) (x 6) = 1 := he (5,6) (by decide)
  have t01 : sqDist (x 0) (x 1) ≤ 2 := ht (0,1) (by decide)
  have e06 : sqDist (x 0) (x 6) = 1 := he (0,6) (by decide)
  have t16 : sqDist (x 1) (x 6) ≤ 2 := ht (1,6) (by decide)
  have s34 : sqDist (x 3) (x 4) ≤ 8/3 := hs (3,4) (by decide)
  have e03 : sqDist (x 0) (x 3) = 1 := he (0,3) (by decide)
  have e13 : sqDist (x 1) (x 3) = 1 := he (1,3) (by decide)
  have e37 : sqDist (x 3) (x 7) = 1 := he (3,7) (by decide)
  have e47 : sqDist (x 4) (x 7) = 1 := he (4,7) (by decide)
  have e07 : sqDist (x 0) (x 7) = 1 := he (0,7) (by decide)
  have t17 : sqDist (x 1) (x 7) ≤ 2 := ht (1,7) (by decide)
  have s35 : sqDist (x 3) (x 5) ≤ 8/3 := hs (3,5) (by decide)
  have e39 : sqDist (x 3) (x 9) = 1 := he (3,9) (by decide)
  have e59 : sqDist (x 5) (x 9) = 1 := he (5,9) (by decide)
  have e19 : sqDist (x 1) (x 9) = 1 := he (1,9) (by decide)
  have t09 : sqDist (x 0) (x 9) ≤ 2 := ht (0,9) (by decide)
  have e23 : sqDist (x 2) (x 3) = 1 := he (2,3) (by decide)
  have e45 : sqDist (x 4) (x 5) = 1 := he (4,5) (by decide)
  have n01 : sqDist (x 0) (x 1) ≠ 1 := hn (0,1) (by decide)
  have h01 : 1 < sqDist (x 0) (x 1) := lt_of_le_of_ne (hl 0 1 (by decide) (by decide) (by decide)) (Ne.symm n01)
  have h10 : 1 < sqDist (x 1) (x 0) := by rw [sqRev]; exact h01
  have t10 : sqDist (x 1) (x 0) ≤ 2 := by rw [sqRev]; exact t01
  have g24 := cross_geo (hl 2 4 (by decide) (by decide) (by decide)) s24 ((sqRev _ _).trans e12) ((sqRev _ _).trans e02) ((sqRev _ _).trans e14) ((sqRev _ _).trans e04) e28 e48 h10 t10 e18 (hl 0 8 (by decide) (by decide) (by decide)) t08
  rw [sqRev (x 1) (x 0)] at g24
  have g25 := cross_geo (hl 2 5 (by decide) (by decide) (by decide)) s25 ((sqRev _ _).trans e02) ((sqRev _ _).trans e12) ((sqRev _ _).trans e05) ((sqRev _ _).trans e15) e26 e56 h01 t01 e06 (hl 1 6 (by decide) (by decide) (by decide)) t16
  have g34 := cross_geo (hl 3 4 (by decide) (by decide) (by decide)) s34 ((sqRev _ _).trans e03) ((sqRev _ _).trans e13) ((sqRev _ _).trans e04) ((sqRev _ _).trans e14) e37 e47 h01 t01 e07 (hl 1 7 (by decide) (by decide) (by decide)) t17
  have g35 := cross_geo (hl 3 5 (by decide) (by decide) (by decide)) s35 ((sqRev _ _).trans e13) ((sqRev _ _).trans e03) ((sqRev _ _).trans e15) ((sqRev _ _).trans e05) e39 e59 h10 t10 e19 (hl 0 9 (by decide) (by decide) (by decide)) t09
  rw [sqRev (x 1) (x 0)] at g35
  have c4 := chord_geo h01.le t01 e02 e12 e03 e13 e04 e14 e23 g24 g34
  have c5 := chord_geo h01.le t01 e02 e12 e03 e13 e05 e15 e23 g25 g35
  have cf := four_sum e02 e12 e03 e13 e04 e14 e05 e15 e23 e45
  linarith only [c4,c5,cf]
end Ten

namespace Ten
open OMA.S_ten_equal_spheres_at_most_25_contacts

private def cv (cert i : ℕ) := (cert >>> (8+4*i)) % 16

private def adjB (g a b : ℕ) : Bool := g.testBit (10*a+b)

private def sharedB (n g a b : ℕ) : List ℕ :=
  (List.range n).filter (fun k => adjB g a k && adjB g b k)

private def okPattern (n g cert : ℕ) (p : Pattern) : Bool :=
  let v := cv cert
  let ok := fun u : ℕ × ℕ => (u.1 < p.k && u.2 < p.k)
  ((List.range p.k).all fun i => v i < n && (List.range i).all fun j => v i != v j) &&
  (p.edges.all fun u => ok u && adjB g (v u.1) (v u.2)) &&
  (p.nonedges.all fun u => ok u && !adjB g (v u.1) (v u.2)) &&
  (p.small.all fun u => ok u && (adjB g (v u.1) (v u.2) || 3 ≤ (sharedB n g (v u.1) (v u.2)).length)) &&
  (p.tight.all fun u => ok u && u.1 != u.2 && (adjB g (v u.1) (v u.2) || 4 ≤ (sharedB n g (v u.1) (v u.2)).length))

def blocks (ps : List Pattern) (n g cert : ℕ) : Bool :=
  match ps[cert % 256]? with
  | some p => okPattern n g cert p
  | none => false

private theorem sharedInfo {G : Graph} {n g a b : ℕ} {x : ℕ → Fin 3 → ℝ}
    (hx : Realized G n x) (hG : ∀ i j, i < n → j < n → g.testBit (10*i+j) = G i j)
    (ha : a < n) (hb : b < n) (i : ℕ) (hi : i < (sharedB n g a b).length) :
    let v := (sharedB n g a b)[i]
    v < n ∧ sqDist (x a) (x v) = 1 ∧ sqDist (x b) (x v) = 1 := by
  let v := (sharedB n g a b)[i]
  have hv : v ∈ sharedB n g a b := List.getElem_mem hi
  simp only [sharedB, List.mem_filter, List.mem_range, Bool.and_eq_true] at hv
  obtain ⟨hn,had,hbd⟩ := hv
  unfold adjB at had hbd
  rw [hG _ _ ha hn, hx.contact _ _ ha hn] at had
  rw [hG _ _ hb hn, hx.contact _ _ hb hn] at hbd
  exact ⟨hn,had.2,hbd.2⟩

private theorem sharedSep {G : Graph} {n g a b : ℕ} {x : ℕ → Fin 3 → ℝ}
    (hx : Realized G n x) (hG : ∀ i j, i < n → j < n → g.testBit (10*i+j) = G i j)
    (ha : a < n) (hb : b < n) (i j : ℕ) (hi : i < (sharedB n g a b).length)
    (hj : j < (sharedB n g a b).length) (hij : i ≠ j) :
    1 ≤ sqDist (x (sharedB n g a b)[i]) (x (sharedB n g a b)[j]) := by
  have nd : (sharedB n g a b).Nodup := List.nodup_range.filter _
  exact hx.dist _ _ (sharedInfo hx hG ha hb i hi).1 (sharedInfo hx hG ha hb j hj).1
    (fun h => hij ((nd.getElem_inj_iff).mp h))

private theorem smallOfShared {G : Graph} {n g a b : ℕ} {x : ℕ → Fin 3 → ℝ}
    (hx : Realized G n x) (hG : ∀ i j, i < n → j < n → g.testBit (10*i+j) = G i j)
    (ha : a < n) (hb : b < n) (hh : 3 ≤ (sharedB n g a b).length) :
    sqDist (x a) (x b) ≤ 8/3 := by
  have h0 := sharedInfo hx hG ha hb 0 (by omega)
  have h1 := sharedInfo hx hG ha hb 1 (by omega)
  have h2 := sharedInfo hx hG ha hb 2 (by omega)
  exact common3 h0.2.1 h1.2.1 h2.2.1 h0.2.2 h1.2.2 h2.2.2
    (sharedSep hx hG ha hb 0 1 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 0 2 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 1 2 (by omega) (by omega) (by decide))

private theorem tightOfShared {G : Graph} {n g a b : ℕ} {x : ℕ → Fin 3 → ℝ}
    (hx : Realized G n x) (hG : ∀ i j, i < n → j < n → g.testBit (10*i+j) = G i j)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (hh : 4 ≤ (sharedB n g a b).length) :
    sqDist (x a) (x b) ≤ 2 := by
  have h0 := sharedInfo hx hG ha hb 0 (by omega)
  have h1 := sharedInfo hx hG ha hb 1 (by omega)
  have h2 := sharedInfo hx hG ha hb 2 (by omega)
  have h3 := sharedInfo hx hG ha hb 3 (by omega)
  exact common4 (hx.dist _ _ ha hb hab) h0.2.1 h1.2.1 h2.2.1 h3.2.1 h0.2.2 h1.2.2 h2.2.2 h3.2.2
    (sharedSep hx hG ha hb 0 1 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 0 2 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 0 3 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 1 2 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 1 3 (by omega) (by omega) (by decide))
    (sharedSep hx hG ha hb 2 3 (by omega) (by omega) (by decide))

theorem blocks_sound {ps : List Pattern} (hp : ∀ p ∈ ps, Blocked p) {G : Graph}
    {n g cert : ℕ} {x : ℕ → Fin 3 → ℝ} (hx : Realized G n x)
    (hG : ∀ i j, i < n → j < n → g.testBit (10*i+j) = G i j)
    (hc : blocks ps n g cert = true) : False := by
  unfold blocks at hc
  split at hc
  next p he =>
    have hm : p ∈ ps := List.mem_of_getElem? he
    simp only [okPattern, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      bne_iff_ne, Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨hv,he1⟩,he2⟩,hs⟩,ht⟩ := hc
    have inj : ∀ i j, i < p.k → j < p.k → i ≠ j → cv cert i ≠ cv cert j := by
      intro i j hi hj hij
      rcases Nat.lt_or_gt_of_ne hij with h|h
      · exact Ne.symm ((hv j hj).2 i h)
      · exact (hv i hi).2 j h
    apply hp p hm (fun i => x (cv cert i))
    · exact fun i j hi hj hij => hx.dist _ _ (hv i hi).1 (hv j hj).1 (inj i j hi hj hij)
    · intro u hu
      obtain ⟨⟨hi,hj⟩,heq⟩ := he1 u hu
      unfold adjB at heq
      rw [hG _ _ (hv _ hi).1 (hv _ hj).1, hx.contact _ _ (hv _ hi).1 (hv _ hj).1] at heq
      exact heq.2
    · intro u hu hdist
      obtain ⟨⟨hi,hj⟩,heq⟩ := he2 u hu
      unfold adjB at heq
      by_cases hii : u.1 = u.2
      · simp [hii, sqDist] at hdist
      rw [hG _ _ (hv _ hi).1 (hv _ hj).1,
        (hx.contact _ _ (hv _ hi).1 (hv _ hj).1).mpr ⟨inj _ _ hi hj hii, hdist⟩] at heq
      contradiction
    · intro u hu
      obtain ⟨⟨hi,hj⟩,hh⟩ := hs u hu
      rcases hh with hadj | hh
      · unfold adjB at hadj
        rw [hG _ _ (hv _ hi).1 (hv _ hj).1, hx.contact _ _ (hv _ hi).1 (hv _ hj).1] at hadj
        exact hadj.2.trans_le (by norm_num)
      exact smallOfShared hx hG (hv _ hi).1 (hv _ hj).1 hh
    · intro u hu
      obtain ⟨⟨⟨hi,hj⟩,hij⟩,hh⟩ := ht u hu
      rcases hh with hadj | hh
      · unfold adjB at hadj
        rw [hG _ _ (hv _ hi).1 (hv _ hj).1, hx.contact _ _ (hv _ hi).1 (hv _ hj).1] at hadj
        exact hadj.2.trans_le (by norm_num)
      exact tightOfShared hx hG (hv _ hi).1 (hv _ hj).1 (inj _ _ hi hj hij) hh
  next => contradiction

end Ten

namespace Ten
open OMA.S_ten_equal_spheres_at_most_25_contacts

/-- A counterexample at a fixed size. We allow size four as an induction endpoint. -/
private structure Large (G : Graph) (n e : ℕ) (x : ℕ → Fin 3 → ℝ) : Prop where
  size : 4 ≤ n ∧ n ≤ 10
  many : (if n = 10 then 26 else 3*n-5) ≤ e
  symm : ∀ i j, G i j = G j i
  diag : ∀ i, G i i = false
  total : ∑ i ∈ Finset.range n, deg G n i = 2*e
  real : Realized G n x

private theorem dsymm (u v : Fin 3 → ℝ) : sqDist u v = sqDist v u := by
  unfold sqDist
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem contactSum {n : ℕ} (x : Fin n → Fin 3 → ℝ) :
    contacts x = ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ sqDist (x i) (x j) = 1 then 1 else 0 := by
  classical
  let q : Fin n × Fin n → Prop := fun ij =>
    ij.1 < ij.2 ∧ sqDist (x ij.1) (x ij.2) = 1
  calc
    _ = (Finset.univ.filter q).card := by
      unfold contacts
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    _ = ∑ ij : Fin n × Fin n, if q ij then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    _ = _ := by rw [Fintype.sum_prod_type]

private theorem doubleContact {n : ℕ} (x : Fin n → Fin 3 → ℝ) (y : ℕ → Fin 3 → ℝ)
    (G : Graph) (hx : ∀ i : Fin n, y i = x i) (hr : Realized G n y) :
    ∑ i ∈ Finset.range n, deg G n i = 2 * contacts x := by
  classical
  let q (i j : Fin n) : ℕ := if i < j ∧ sqDist (x i) (x j) = 1 then 1 else 0
  have h (i j : Fin n) : (G i j).toNat = q i j + q j i := by
    have hi := hr.contact i j i.isLt j.isLt
    rw [hx, hx, ne_eq, Fin.val_inj] at hi
    have he : (G i j).toNat = if i ≠ j ∧ sqDist (x i) (x j) = 1 then 1 else 0 := by
      simp only [ne_eq, ← hi]
      cases G i j <;> simp
    rw [he]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [q, hlt, hlt.ne, not_lt_of_ge hlt.le]
    · simp [q]
    · simp [q, hgt, hgt.ne', not_lt_of_ge hgt.le, dsymm (x j) (x i)]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (G i j).toNat := by
      unfold deg
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      exact (Fin.sum_univ_eq_sum_range (fun j => (G i j).toNat) n).symm
    _ = (∑ i : Fin n, ∑ j : Fin n, q i j) + (∑ i : Fin n, ∑ j : Fin n, q j i) := by
      simp only [h, Finset.sum_add_distrib]
    _ = _ := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => q j i)]
      rw [two_mul, contactSum]

private theorem initial (bad : ¬ ∀ x : Fin 10 → Fin 3 → ℝ, Packing x → contacts x ≤ 25) :
    ∃ e G x, Large G 10 e x := by
  classical
  push Not at bad
  obtain ⟨x,hx,hx'⟩ := bad
  let y (i : ℕ) := if h : i < 10 then x ⟨i,h⟩ else 0
  let G : Graph := fun i j => decide (i ≠ j ∧ sqDist (y i) (y j) = 1)
  have hy (i : Fin 10) : y i = x i := by simp [y]
  have hr : Realized G 10 y := by
    constructor
    · intro i j hi hj hne
      simpa [y,hi,hj] using hx ⟨i,hi⟩ ⟨j,hj⟩ (by simpa using hne)
    · intro i j _ _
      simp only [G, decide_eq_true_eq]
  refine ⟨contacts x, G, y, ⟨by omega, by simp; omega, ?_, ?_, doubleContact x y G hy hr, hr⟩⟩
  · intro i j
    simp only [G, dsymm (y i) (y j), show i ≠ j ↔ j ≠ i from ne_comm]
  · intro i
    simp [G]

private theorem no_four {G : Graph} {e : ℕ} {x : ℕ → Fin 3 → ℝ} (L : Large G 4 e x) :
    False := by
  have h (i : ℕ) (hi : i ∈ Finset.range 4) : deg G 4 i ≤ 3 := by
    let f (j : ℕ) := (G i j).toNat
    have le := Finset.sum_le_card_nsmul ((Finset.range 4).erase i) f 1
      (fun j _ => Bool.toNat_le _)
    have he := Finset.add_sum_erase (Finset.range 4) f hi
    rw [Finset.card_erase_of_mem hi, Finset.card_range] at le
    rw [← show f i + (∑ j ∈ (Finset.range 4).erase i, f j) = deg G 4 i from he]
    simpa [f, L.diag] using le
  have hu := Finset.sum_le_card_nsmul (Finset.range 4) (deg G 4) 3 h
  rw [L.total, Finset.card_range] at hu
  have hl := L.many
  norm_num at hu hl
  omega

private theorem splitTotal (G : Graph) (n : ℕ) (hs : ∀ i j, G i j = G j i)
    (hd : ∀ i, G i i = false) :
    ∑ i ∈ Finset.range (n+1), deg G (n+1) i =
      (∑ i ∈ Finset.range n, deg G n i) + 2 * deg G (n+1) n := by
  have hr : deg G (n+1) n = deg G n n := by
    simp [deg, Finset.sum_range_succ, hd]
  have h (i : ℕ) : deg G (n+1) i = deg G n i + (G n i).toNat := by
    unfold deg
    rw [Finset.sum_range_succ, hs i n]
  rw [Finset.sum_range_succ, hr, Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  unfold deg
  omega

private def relabel (G : Graph) (π : Equiv.Perm ℕ) : Graph := fun i j => G (π i) (π j)

private theorem rangePerm (π : Equiv.Perm ℕ) {n : ℕ} (h : ∀ z, π z < n ↔ z < n) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f (π i) = ∑ i ∈ Finset.range n, f i :=
  Finset.sum_equiv π (by intro i; simp only [Finset.mem_range, h]) (fun _ _ => rfl)

private theorem degPerm (G : Graph) (π : Equiv.Perm ℕ) {n : ℕ} (h : ∀ z, π z < n ↔ z < n)
    (i : ℕ) : deg (relabel G π) n i = deg G n (π i) :=
  rangePerm π h (fun j => (G (π i) j).toNat)

private theorem moveLarge {G : Graph} {e n : ℕ} {x : ℕ → Fin 3 → ℝ} (L : Large G n e x)
    (π : Equiv.Perm ℕ) (h : ∀ z, π z < n ↔ z < n) :
    Large (relabel G π) n e (x ∘ π) := by
  refine ⟨L.size, L.many, (fun i j => L.symm _ _), (fun i => L.diag _), ?_, ?_⟩
  · simp only [degPerm G π h]
    rw [rangePerm π h (deg G n), L.total]
  · constructor
    · intro i j hi hj hne
      exact L.real.dist _ _ ((h i).2 hi) ((h j).2 hj) (π.injective.ne hne)
    · intro i j hi hj
      simp only [relabel, Function.comp_apply, L.real.contact _ _ ((h i).2 hi) ((h j).2 hj),
        ne_eq, Equiv.apply_eq_iff_eq]

private abbrev Score (n : ℕ) :=
  Lex (Fin n → ℕ) ×ₗ Lex (Fin n → Lex (Fin n → Bool))

private def signature (G : Graph) (n : ℕ) : Score n :=
  toLex (toLex (fun i : Fin n => deg G n i),
    toLex (fun i : Fin n => toLex (fun j : Fin n => G i j)))

private theorem bestLarge {n e : ℕ} {G : Graph} {x : ℕ → Fin 3 → ℝ} (L : Large G n e x) :
    ∃ H y, Large H n e y ∧ ∀ K z, Large K n e z → signature K n ≤ signature H n := by
  classical
  let restrict (K : Graph) := fun i j : Fin n => K i j
  let score (A : Fin n → Fin n → Bool) : Score n :=
    toLex (toLex (fun i : Fin n => ∑ j, (A i j).toNat),
      toLex (fun i : Fin n => toLex (A i)))
  have same (K : Graph) : score (restrict K) = signature K n := by
    have d (i : Fin n) : ∑ j : Fin n, (K i j).toNat = deg K n i :=
      Fin.sum_univ_eq_sum_range (fun j => (K i j).toNat) n
    simp only [score, restrict, signature, d]
  let S := Finset.univ.filter (fun A : Fin n → Fin n → Bool =>
    ∃ K z, Large K n e z ∧ restrict K = A)
  have mem (A : Fin n → Fin n → Bool) :
      A ∈ S ↔ ∃ K z, Large K n e z ∧ restrict K = A := by simp [S]
  have ne : S.Nonempty := ⟨restrict G, (mem _).2 ⟨G,x,L,rfl⟩⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image S score ne
  obtain ⟨H,y,hH,rfl⟩ := (mem A).1 hA
  refine ⟨H,y,hH,?_⟩
  intro K z hK
  rw [← same K, ← same H]
  exact hmax _ ((mem _).2 ⟨K,z,hK,rfl⟩)

private theorem rankLt {n i : ℕ} {G H : Graph} (hi : i < n)
    (prev : ∀ r < i, deg G n r = deg H n r) (less : deg G n i < deg H n i) :
    signature G n < signature H n := by
  unfold signature
  exact Prod.Lex.left _ _ ⟨⟨i,hi⟩, fun j hj => prev j hj, less⟩

private theorem matrixLt {n i j : ℕ} {G H : Graph} (hi : i < n) (hj : j < n)
    (deq : ∀ r, deg G n r = deg H n r)
    (prev : ∀ r < i, ∀ c, G r c = H r c)
    (left : ∀ c < j, G i c = H i c) (less : G i j < H i j) :
    signature G n < signature H n := by
  have d : (fun r : Fin n => deg G n r) = (fun r : Fin n => deg H n r) :=
    funext fun r => deq r
  unfold signature
  rw [d]
  apply Prod.Lex.right
  refine ⟨⟨i,hi⟩, ?_, ⟨⟨j,hj⟩, fun c hc => left c hc, less⟩⟩
  intro r hr
  exact congrArg toLex (funext (fun c : Fin n => prev r hr c))

private theorem swapRange {i j n : ℕ} (h : i < j) (hj : j < n) (r : ℕ) :
    Equiv.swap i j r < n ↔ r < n := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem degreeOrder {G : Graph} {n e : ℕ} {x : ℕ → Fin 3 → ℝ}
    (L : Large G n e x) (best : ∀ K z, Large K n e z → signature K n ≤ signature G n)
    (i j : ℕ) (h : i < j) (hj : j < n) : deg G n j ≤ deg G n i := by
  by_contra! hlt
  have hr := swapRange h hj
  apply not_lt_of_ge (best _ _ (moveLarge L _ hr))
  apply rankLt (h.trans hj)
  · intro r hr'
    rw [degPerm G _ hr, Equiv.swap_apply_of_ne_of_ne hr'.ne (hr'.trans h).ne]
  · rw [degPerm G _ hr, Equiv.swap_apply_left]
    exact hlt

private theorem rowOrder {G : Graph} {n e : ℕ} {x : ℕ → Fin 3 → ℝ}
    (L : Large G n e x) (best : ∀ K z, Large K n e z → signature K n ≤ signature G n)
    (i j k : ℕ) (h : i < j) (hj : j < n) (hd : deg G n i = deg G n j)
    (hk : k < n) (hi' : k ≠ i) (hj' : k ≠ j)
    (prev : ∀ r < k, r ≠ i → r ≠ j → G i r = G j r)
    (hot : G j k = true) : G i k = true := by
  by_contra cold
  have hfalse : G i k = false := Bool.eq_false_iff.mpr cold
  have hr := swapRange h hj
  let H := relabel G (Equiv.swap i j)
  have dh (r : ℕ) : deg G n r = deg H n r := by
    unfold H
    rw [degPerm G _ hr, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> first | exact hd | exact hd.symm | rfl
  have same (r : ℕ) (ri : r < i) (rk : r < k) (c : ℕ) : G r c = H r c := by
    have s := prev r rk ri.ne (ri.trans h).ne
    rw [L.symm i r, L.symm j r] at s
    unfold H relabel
    rw [Equiv.swap_apply_of_ne_of_ne ri.ne (ri.trans h).ne, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> first | exact s | exact s.symm | rfl
  apply not_lt_of_ge (best H _ (moveLarge L _ hr))
  rcases lt_or_gt_of_ne hi' with hki | hik
  · apply matrixLt hk (h.trans hj) dh
    · intro r rk
      exact same r (rk.trans hki) rk
    · intro c hc
      unfold H relabel
      rw [Equiv.swap_apply_of_ne_of_ne hi' hj', Equiv.swap_apply_of_ne_of_ne hc.ne (hc.trans h).ne]
    · unfold H relabel
      rw [Equiv.swap_apply_of_ne_of_ne hi' hj', Equiv.swap_apply_left, L.symm k i,
        L.symm k j, hfalse, hot]
      exact Bool.false_lt_true
  · apply matrixLt (h.trans hj) hk dh
    · intro r ri
      exact same r ri (ri.trans hik)
    · intro c hc
      unfold H relabel
      rw [Equiv.swap_apply_left]
      by_cases ci : c = i
      · subst c
        rw [Equiv.swap_apply_left, L.diag, L.diag]
      by_cases cj : c = j
      · subst c
        rw [Equiv.swap_apply_right, L.symm i j]
      rw [Equiv.swap_apply_of_ne_of_ne ci cj]
      exact prev c hc ci cj
    · unfold H relabel
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi' hj', hfalse, hot]
      exact Bool.false_lt_true

private def admits (n : ℕ) := ∃ e G x, Large G n e x

private theorem minDegree {G : Graph} {n e : ℕ} {x : ℕ → Fin 3 → ℝ}
    (L : Large G n e x) (minimal : ∀ m < n, ¬ admits m)
    (hs : ∀ i j, i < j → j < n → deg G n j ≤ deg G n i)
    (i : ℕ) (hi : i < n) : e - (3*n-9) ≤ deg G n i := by
  obtain _ | m := n
  · omega
  have sz := L.size
  have lb : 5 ≤ m+1 := by
    by_contra hh
    have me : m = 3 := by omega
    subst m
    exact no_four L
  have hd : deg G (m+1) m ≤ deg G (m+1) i := by
    by_cases h : i = m
    · rw [h]
    exact hs i m (by omega) (by omega)
  by_contra! bad
  apply minimal m (by omega)
  have hsum := L.total
  rw [splitTotal G m L.symm L.diag] at hsum
  refine ⟨e - deg G (m+1) m, G, x, ⟨by omega, ?_, L.symm, L.diag, by omega, ?_⟩⟩
  · rw [if_neg (show m ≠ 10 by omega)]
    omega
  · exact ⟨fun i j h₁ h₂ => L.real.dist i j (by omega) (by omega),
      fun i j h₁ h₂ => L.real.contact i j (by omega) (by omega)⟩

theorem canon (bad : ¬ ∀ x : Fin 10 → Fin 3 → ℝ, Packing x → contacts x ≤ 25) :
    ∃ n e G x, Ordered G n e ∧ Realized G n x := by
  classical
  have existsN : ∃ n, admits n := ⟨10, initial bad⟩
  let n := Nat.find existsN
  have minimal (m : ℕ) (hm : m < n) : ¬ admits m := Nat.find_min existsN hm
  have wit : admits n := Nat.find_spec existsN
  obtain ⟨e,H,y,Hlarge⟩ := wit
  obtain ⟨G,x,L,best⟩ := bestLarge Hlarge
  have size := L.size
  have hn : n ≠ 4 := by
    intro heq
    apply no_four (G := G) (e := e) (x := x)
    rw [← heq]
    exact L
  have hs := degreeOrder L best
  exact ⟨n,e,G,x, ⟨by omega, L.many, L.symm, L.diag, minDegree L minimal hs,
    L.total, hs, rowOrder L best⟩, L.real⟩

end Ten

namespace Ten

def cell (g i j : ℕ) : Bool := g.testBit (10*i+j)

def rowMask (g u k : ℕ) : ℕ := (g >>> (10*u)) % (2^k)

def ties (g a k : ℕ) : Bool :=
  (rowMask g a k ||| (3 <<< a)) == (rowMask g (a+1) k ||| (3 <<< a))

def allow (D : ℕ → ℕ) (g i j : ℕ) : Bool :=
  (i == 0 || cell g (i-1) j || D (i-1) != D i || !ties g (i-1) j) &&
  (j == i+1 || cell g i (j-1) || D (j-1) != D j || !ties g (j-1) i)

def newEdges (g i j : ℕ) : ℕ := g ||| (1 <<< (10*i+j)) ||| (1 <<< (10*j+i))

def lower (r : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ :=
  fun a => if a == i || a == j then r a - 1 else r a

def sweep (F : ℕ → Bool) (n : ℕ) (D : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _, _, _ => false
  | t+1, i, j, g, r =>
    if n ≤ i+1 then F g else
    let a := if j+1 = n then i+1 else i
    let b := if j+1 = n then i+2 else j+1
    (if r i < n-j ∧ r j < n-i-1 then sweep F n D t a b g r else true) &&
    (if 0 < r i ∧ 0 < r j ∧ allow D g i j then
      sweep F n D t a b (newEdges g i j) (lower r i j) else true)

def start (F : ℕ → Bool) (n : ℕ) (D : ℕ → ℕ) : Bool :=
  sweep F n D 46 0 1 0 D

end Ten

namespace Ten

/-- The two forced bits ignore the two labels that will be exchanged. -/
private theorem tieAgree {g a k : ℕ} (ht : ties g a k = true)
    (u : ℕ) (hu : u < k) (hne : u ≠ a) (hne' : u ≠ a+1) :
    cell g a u = cell g (a+1) u := by
  have bit : ((3 : ℕ) <<< a).testBit u = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases h : u ≥ a
    · have hlt : 3 < 2^(u-a) := lt_of_lt_of_le (by decide : 3 < 2^2)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
    · simp [h]
  unfold ties at ht
  have he := congrArg (fun x : ℕ => x.testBit u) (eq_of_beq ht)
  simpa only [Nat.testBit_or, bit, Bool.or_false, rowMask, Nat.testBit_mod_two_pow,
    decide_eq_true hu, Bool.true_and, Nat.testBit_shiftRight, cell] using he

private theorem allowPart {flag v t : Bool} {x y : ℕ}
    (h : flag = false → x = y → t = true → v = true) :
    (flag || v || x != y || !t) = true := by
  cases hf : flag
  · by_cases he : x = y
    · cases ht : t
      · simp
      · simp [h hf he ht]
    · simp [he]
  · simp

theorem permit {G : Graph} {n e i j g : ℕ} {D : ℕ → ℕ}
    (h : Ordered G n e) (hd : ∀ k < n, D k = deg G n k) (hij : i < j) (hj : j < n)
    (hs : ∀ u v, u < n → v < n →
      (u < i ∨ v < i ∨ u = i ∧ v < j ∨ v = i ∧ u < j) → cell g u v = G u v)
    (hij' : G i j = true) : allow D g i j = true := by
  unfold allow
  rw [Bool.and_eq_true]
  constructor
  · apply allowPart
    intro flag d t
    have hi : i ≠ 0 := by simpa using flag
    have si : i-1+1 = i := by omega
    rw [hd (i-1) (by omega), hd i (by omega)] at d
    rw [hs (i-1) j (by omega) hj (by omega)]
    refine h.lexrow (i-1) i j (by omega) (by omega) d hj (by omega) (by omega) ?_ hij'
    intro u hu u1 u2
    have he := tieAgree t u hu u1 (by omega)
    rw [si, hs (i-1) u (by omega) (by omega) (by omega),
      hs i u (by omega) (by omega) (by omega)] at he
    exact he
  · apply allowPart
    intro flag d t
    have hj' : j ≠ i+1 := by simpa using flag
    have sj : j-1+1 = j := by omega
    rw [hd (j-1) (by omega), hd j hj] at d
    rw [hs i (j-1) (by omega) (by omega) (by omega), h.symm i (j-1)]
    refine h.lexrow (j-1) j i (by omega) hj d (by omega) (by omega) (by omega)
      ?_ (by rw [h.symm j i]; exact hij')
    intro u hu u1 u2
    have he := tieAgree t u hu u1 (by omega)
    rw [sj, hs (j-1) u (by omega) (by omega) (by omega),
      hs j u (by omega) (by omega) (by omega)] at he
    exact he

end Ten

namespace Ten

def Seen (i j u v : ℕ) : Prop :=
  u < i ∨ v < i ∨ u = i ∧ v < j ∨ v = i ∧ u < j

def Stored (G : Graph) (n i j g : ℕ) : Prop :=
  ∀ u v, u < n → v < n → (cell g u v = true ↔ G u v = true ∧ Seen i j u v)

theorem stored_read {G : Graph} {n i j g : ℕ} (hg : Stored G n i j g) (u v : ℕ)
    (hu : u < n) (hv : v < n) (hs : Seen i j u v) : cell g u v = G u v := by
  apply Bool.eq_iff_iff.mpr
  exact (hg u v hu hv).trans (and_iff_left hs)

theorem stored_start {G : Graph} {n e : ℕ} (h : Ordered G n e) : Stored G n 0 1 0 := by
  intro u v _ _
  have hh : Seen 0 1 u v → u = v := by unfold Seen; omega
  simp only [cell,Nat.zero_testBit,Bool.false_eq_true,false_iff]
  rintro ⟨he,hs⟩
  rw [hh hs,h.diag] at he
  contradiction

theorem stored_end {G : Graph} {n e i j g : ℕ} (h : Ordered G n e) (hg : Stored G n i j g)
    (hi : n ≤ i+1) (u v : ℕ) (hu : u < n) (hv : v < n) : cell g u v = G u v := by
  by_cases he : u=v
  · subst v
    exact Bool.eq_iff_iff.mpr (by rw [hg u u hu hu,h.diag];simp)
  exact stored_read hg u v hu hv (by unfold Seen;omega)

private theorem codeUnique {i j u v : ℕ} (hj : j < 10) (hv : v < 10) :
    ((1:ℕ) <<< (10*i+j)).testBit (10*u+v) = true ↔ u=i ∧ v=j := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

def advanceG (G : Graph) (i j g : ℕ) : ℕ :=
  if G i j then newEdges g i j else g

set_option maxHeartbeats 1000000 in
theorem stored_next {G : Graph} {n e i j g : ℕ}
    (h : Ordered G n e) (hg : Stored G n i j g) (hij : i < j) (hj : j < n) :
    Stored G n (if j+1=n then i+1 else i) (if j+1=n then i+2 else j+1)
      (advanceG G i j g) := by
  intro u v hu hv
  have h10 := h.size.2
  have hstep : cell (advanceG G i j g) u v = true ↔
      cell g u v = true ∨ G i j = true ∧ ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) := by
    cases hz : G i j
    · simp [advanceG,hz]
    · simp only [advanceG,hz, ↓reduceIte,newEdges,cell,Nat.testBit_or,
        Bool.or_eq_true, codeUnique (i:=i) (j:=j) (u:=u) (v:=v) (by omega) (by omega),
        codeUnique (i:=j) (j:=i) (u:=u) (v:=v) (by omega) (by omega)]
      tauto
  rw [hstep, hg u v hu hv]
  by_cases eq : u=v
  · subst v
    rw [h.diag]
    simp only [Bool.false_eq_true, false_and, false_or, iff_false]
    rintro ⟨_,h'⟩
    omega
  have hs : Seen (if j+1=n then i+1 else i) (if j+1=n then i+2 else j+1) u v ↔
      Seen i j u v ∨ (u=i ∧ v=j) ∨ (u=j ∧ v=i) := by
    unfold Seen
    split <;> omega
  rw [hs]
  have sub : (u=i ∧ v=j) ∨ (u=j ∧ v=i) → G u v = G i j := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact h.symm _ _
  by_cases H : (u=i ∧ v=j) ∨ (u=j ∧ v=i)
  · rw [sub H]
    simp only [H,or_true,and_true, or_iff_right_of_imp (And.left)]
  · simp only [H, and_false, or_false]

end Ten

namespace Ten
open Finset

def tailCount (G : Graph) (n u l : ℕ) : ℕ :=
  ∑ a ∈ Finset.Ico l n, (G u a).toNat

private lemma tail_step (G : Graph) {i n : ℕ} (hi : i < n) (u : ℕ) :
    tailCount G n u i = (G u i).toNat + tailCount G n u (i+1) := by
  unfold tailCount
  have e : Finset.Ico i n = insert i (Finset.Ico (i+1) n) := by
    ext x
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [e, Finset.sum_insert (by simp)]

private lemma tail_le (G : Graph) (n u l : ℕ) :
    tailCount G n u l ≤ n-l := by
  calc
    _ ≤ ∑ _ ∈ Finset.Ico l n, (1 : ℕ) := Finset.sum_le_sum (fun k _ => by cases G u k <;> simp)
    _ = _ := by simp

private lemma tail_strict {G : Graph} {n e : ℕ} (h : Ordered G n e) {u l : ℕ}
    (hl : l ≤ u) (hu : u < n) : tailCount G n u l < n-l := by
  calc
    _ < ∑ _ ∈ Finset.Ico l n, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro k _
        cases G u k <;> simp
      · exact ⟨u, Finset.mem_Ico.mpr ⟨hl, hu⟩, by simp [h.diag]⟩
    _ = _ := by simp

structure Residual (G : Graph) (n i j : ℕ) (r : ℕ → ℕ) : Prop where
  curr : r i = tailCount G n i j
  rest : ∀ u, i < u → u < n →
    r u = tailCount G n u (i+1) + (if j ≤ u then (G u i).toNat else 0)

theorem firstResidual {G : Graph} {n e : ℕ} {D : ℕ → ℕ}
    (h : Ordered G n e) (hd : ∀ k < n, D k = deg G n k) :
    Residual G n 0 1 D := by
  have hn : 0 < n := by have := h.size; omega
  have eqn (u : ℕ) (hu : u < n) : D u = (G u 0).toNat + tailCount G n u 1 := by
    rw [hd u hu, ← tail_step G hn]
    simp [tailCount, deg, Nat.Ico_zero_eq_range]
  constructor
  · simpa [h.diag] using eqn 0 hn
  · intro u hi hu
    rw [eqn u hu, if_pos (show 1 ≤ u from hi), add_comm]

theorem canZero {G : Graph} {n e i j : ℕ} {r : ℕ → ℕ}
    (h : Ordered G n e) (hij : i < j) (hj : j < n)
    (hr : Residual G n i j r) (hz : G i j = false) :
    r i < n-j ∧ r j < n-i-1 := by
  rw [hr.curr, tail_step G hj, hr.rest j hij hj, h.symm j i, hz]
  have ht := tail_le G n i (j+1)
  have hu := tail_strict (l:=i+1) h hij hj
  simp only [Bool.toNat_false, zero_add, ite_self, add_zero]
  omega

theorem canOne {G : Graph} {n e i j : ℕ} {r : ℕ → ℕ}
    (h : Ordered G n e) (hij : i < j) (hj : j < n)
    (hr : Residual G n i j r) (hz : G i j = true) : 0 < r i ∧ 0 < r j := by
  rw [hr.curr, tail_step G hj, hr.rest j hij hj, h.symm j i, hz]
  simp

def advanceR (G : Graph) (i j : ℕ) (r : ℕ → ℕ) :=
  if G i j then lower r i j else r

theorem nextResidual {G : Graph} {n e i j : ℕ} {r : ℕ → ℕ}
    (h : Ordered G n e) (hij : i < j) (hj : j < n) (hr : Residual G n i j r) :
    Residual G n (if j+1=n then i+1 else i) (if j+1=n then i+2 else j+1)
      (advanceR G i j r) := by
  have hi : i+1 < n := by omega
  have fi : advanceR G i j r i = tailCount G n i (j+1) := by
    have hv := hr.curr
    rw [tail_step G hj] at hv
    cases hg : G i j <;> simp [advanceR, lower, hg, hv]
  have fu (u : ℕ) (hu : i < u) (hn : u < n) :
      advanceR G i j r u = tailCount G n u (i+1) +
        (if j+1 ≤ u then (G u i).toNat else 0) := by
    have hiu : u ≠ i := by omega
    by_cases he : u = j
    · subst u
      cases hg : G i j <;> simp [advanceR, lower, hg, hr.rest j hu hn, h.symm j i]
    · have eq : (j ≤ u) ↔ (j+1 ≤ u) := by omega
      cases hg : G i j <;> simp [advanceR, lower, hg, hiu, he, hr.rest u hu hn, eq]
  by_cases hn : j+1=n
  · simp only [if_pos hn]
    constructor
    · rw [fu _ (by omega) hi, if_neg (by omega), add_zero, tail_step G hi, h.diag]
      simp
    · intro u hu hu'
      rw [fu _ (by omega) hu', if_neg (by omega), add_zero, tail_step G hi,
        if_pos (show i+2 ≤ u from hu), add_comm]
  · simp only [if_neg hn]
    exact ⟨fi, fu⟩

end Ten

namespace Ten

def degRec (F : ℕ → ℕ → Bool) (n lo : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, left, _, D => if left = 0 then start (F n) n D else true
  | r+1, i, left, hi, D =>
    (List.range (hi+1)).all fun d =>
      if lo ≤ d ∧ d + r*lo ≤ left ∧ left ≤ (r+1)*d then
        degRec F n lo r (i+1) (left-d) d (fun j => if j == i then d else D j)
      else true

def degreeCheck (F : ℕ → ℕ → Bool) (n e : ℕ) : Bool :=
  degRec F n (e-(3*n-9)) n 0 (2*e) (n-1) (fun _ => 0)

private theorem degUnder {G : Graph} {n e : ℕ} (h : Ordered G n e) (i : ℕ) (hi : i < n) :
    deg G n i < n := by
  calc
    deg G n i < ∑ _j ∈ Finset.range n, (1 : ℕ) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_range.mpr hi, ?_⟩
      · cases G i j <;> decide
      · simp [h.diag]
    _ = n := by simp

theorem degRec_sound {G : Graph} {n e : ℕ} (h : Ordered G n e) (F : ℕ → ℕ → Bool)
    (r i left hi : ℕ) (D : ℕ → ℕ) (hr : i+r=n) (hd : ∀ j < i, D j = deg G n j)
    (hs : left = ∑ j ∈ Finset.range r, deg G n (i+j))
    (hh : i < n → deg G n i ≤ hi)
    (hc : degRec F n (e-(3*n-9)) r i left hi D = true) :
    ∃ D : ℕ → ℕ, (∀ j < n, D j = deg G n j) ∧ start (F n) n D = true := by
  induction r generalizing i left hi D with
  | zero =>
    have hi : i = n := by omega
    have hl : left = 0 := by simpa using hs
    exact ⟨D, hi ▸ hd, by simpa only [degRec, hl, if_true] using hc⟩
  | succ r ih =>
    have hin : i < n := by omega
    have hd0 := h.degree i hin
    have hd1 := hh hin
    have hs' : left = (∑ j ∈ Finset.range r, deg G n (i+1+j)) + deg G n i := by
      rw [hs, Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    have low : r * (e-(3*n-9)) ≤ ∑ j ∈ Finset.range r, deg G n (i+1+j) := by
      calc
        _ = ∑ _j ∈ Finset.range r, (e-(3*n-9)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => h.degree _ (by
          have hJ := Finset.mem_range.mp hj
          omega)
    have high : (∑ j ∈ Finset.range r, deg G n (i+1+j)) ≤ r * deg G n i := by
      calc
        _ ≤ ∑ _j ∈ Finset.range r, deg G n i := by
          apply Finset.sum_le_sum
          intro j hj
          have hJ := Finset.mem_range.mp hj
          exact h.sorted i _ (by omega) (by omega)
        _ = _ := by simp
    have feasible : e-(3*n-9) ≤ deg G n i ∧ deg G n i + r*(e-(3*n-9)) ≤ left ∧
        left ≤ (r+1)*deg G n i := by
      rw [Nat.succ_mul r (deg G n i)]
      omega
    rw [degRec, List.all_eq_true] at hc
    specialize hc (deg G n i) (List.mem_range.mpr (Nat.lt_succ_of_le hd1))
    rw [if_pos feasible] at hc
    refine ih (i+1) (left-deg G n i) (deg G n i)
      (fun j => if j == i then deg G n i else D j) (by omega) ?_ (by omega) ?_ hc
    · intro j hj
      by_cases hji : j = i
      · simp [hji]
      · simpa [hji] using hd j (by omega)
    · exact fun hnext => h.sorted i (i+1) (by omega) hnext

theorem orderedStart {G : Graph} {n e : ℕ} (h : Ordered G n e) (F : ℕ → ℕ → Bool)
    (hc : ∀ n e : ℕ, 5 ≤ n → n ≤ 10 → (if n=10 then 26 else 3*n-5) ≤ e →
      n*(e-(3*n-9)) ≤ 2*e → degreeCheck F n e = true) :
    ∃ D : ℕ → ℕ, (∀ i < n, D i = deg G n i) ∧ start (F n) n D = true := by
  have he : n*(e-(3*n-9)) ≤ 2*e := by
    calc
      _ = ∑ _i ∈ Finset.range n, (e-(3*n-9)) := by simp
      _ ≤ ∑ i ∈ Finset.range n, deg G n i :=
        Finset.sum_le_sum fun i hi => h.degree i (Finset.mem_range.mp hi)
      _ = _ := h.total
  refine degRec_sound h F n 0 (2*e) (n-1) (fun _ => 0)
    (by omega) (by intro j hj; omega) ?_ ?_ (hc n e h.size.1 h.size.2 h.many he)
  · simpa using h.total.symm
  · intro hn
    have := degUnder h 0 hn
    omega

end Ten

namespace Ten

def degKey : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | r+1, D => degKey r D + (D r <<< (4*r))

def sliceRec (F : ℕ → ℕ → Bool) (n lo buckets idx : ℕ) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, left, _, D =>
    if left = 0 ∧ (degKey n D % 125) % buckets = idx then start (F n) n D else true
  | r+1, i, left, hi, D =>
    (List.range (hi+1)).all fun d =>
      if lo ≤ d ∧ d + r*lo ≤ left ∧ left ≤ (r+1)*d then
        sliceRec F n lo buckets idx r (i+1) (left-d) d (fun j => if j == i then d else D j)
      else true

def sliceCheck (F : ℕ → ℕ → Bool) (n e buckets idx : ℕ) : Bool :=
  sliceRec F n (e-(3*n-9)) buckets idx n 0 (2*e) (n-1) (fun _ => 0)

private theorem sliceRec_sound {F : ℕ → ℕ → Bool} {n lo buckets : ℕ}
    (hb : 0 < buckets) (r i left hi : ℕ) (D : ℕ → ℕ)
    (hc : ∀ idx < buckets, sliceRec F n lo buckets idx r i left hi D = true) :
    degRec F n lo r i left hi D = true := by
  induction r generalizing i left hi D with
  | zero =>
    have hk := hc _ (Nat.mod_lt (degKey n D % 125) hb)
    simpa only [sliceRec, degRec, and_true] using hk
  | succ r ih =>
    rw [degRec, List.all_eq_true]
    intro d hd
    split
    next h =>
      apply ih
      intro idx hidx
      have hk := hc idx hidx
      rw [sliceRec, List.all_eq_true] at hk
      specialize hk d hd
      rw [if_pos h] at hk
      exact hk
    next => rfl

theorem allSlices {F : ℕ → ℕ → Bool} {n e buckets : ℕ} (hb : 0 < buckets)
    (hc : ∀ idx < buckets, sliceCheck F n e buckets idx = true) :
    degreeCheck F n e = true :=
  sliceRec_sound hb n 0 (2*e) (n-1) (fun _ => 0) hc

end Ten

namespace Ten

private lemma sweep_sound {G : Graph} {n e : ℕ} (h : Ordered G n e) {D : ℕ → ℕ}
    (hd : ∀ k < n, D k = deg G n k) (F : ℕ → Bool)
    {t i j g : ℕ} {r : ℕ → ℕ}
    (hi : i < n) (hij : i < j) (hj : j ≤ n)
    (face : j = n → i+1 = n)
    (fuel : (n-i)*(n-i-1) < 2*t + 2*(j-i-1))
    (hg : Stored G n i j g) (hr : Residual G n i j r)
    (hc : sweep F n D t i j g r = true) :
    ∃ m, F m = true ∧ ∀ u v, u < n → v < n → cell m u v = G u v := by
  induction t generalizing i j g r with
  | zero => simp [sweep] at hc
  | succ t ih =>
    rw [sweep] at hc
    by_cases he : n ≤ i+1
    · rw [if_pos he] at hc
      exact ⟨g, hc, stored_end h hg he⟩
    rw [if_neg he] at hc
    have hlt : j < n := by omega
    let a := if j+1=n then i+1 else i
    let b := if j+1=n then i+2 else j+1
    change (_ && _) = true at hc
    obtain ⟨hc0,hc1⟩ := Bool.and_eq_true_iff.mp hc
    have next : sweep F n D t a b (advanceG G i j g) (advanceR G i j r) = true := by
      cases hz : G i j
      · have hzero := canZero h hij hlt hr hz
        rw [if_pos hzero] at hc0
        simpa only [advanceG, advanceR,hz,Bool.false_eq_true,↓reduceIte] using hc0
      · have hone := canOne h hij hlt hr hz
        have allow' : allow D g i j = true := permit h hd hij hlt (stored_read hg) hz
        rw [if_pos ⟨hone.1, hone.2, allow'⟩] at hc1
        simpa only [advanceG, advanceR,hz,↓reduceIte] using hc1
    have hstep : (n-a)*(n-a-1) < 2*t + 2*(b-a-1) := by
      by_cases hl : j+1=n
      · have hq : n-i = (n-(i+1)) + 1 := by omega
        have hs : n-i-1 = n-(i+1) := by omega
        rw [hs,hq,show j-i-1 = n-(i+1)-1 by omega] at fuel
        simp only [a,b,if_pos hl]
        have hx : n-(i+1) = n-(i+1)-1+1 := by omega
        nlinarith
      · simp only [a,b,if_neg hl]
        omega
    refine ih ?_ ?_ ?_ ?_ hstep (stored_next h hg hij hlt) (nextResidual h hij hlt hr) next
    all_goals simp only [a,b]; split <;> omega

theorem covered {G : Graph} {n e : ℕ} (h : Ordered G n e) (F : ℕ → ℕ → Bool)
    (hc : ∀ n e : ℕ, 5 ≤ n → n ≤ 10 → (if n=10 then 26 else 3*n-5) ≤ e →
      n*(e-(3*n-9)) ≤ 2*e → degreeCheck F n e = true) :
    ∃ m, F n m = true ∧ ∀ u v, u < n → v < n → m.testBit (10*u+v) = G u v := by
  obtain ⟨D,hd,hs⟩ := orderedStart h F hc
  have hf : (n-0)*(n-0-1) < 2*46 + 2*(1-0-1) := by
    have := h.size
    have : n*(n-1) ≤ 10*9 := Nat.mul_le_mul (by omega) (by omega)
    simp only [Nat.sub_zero]; omega
  have := h.size
  exact sweep_sound h hd (F n) (by omega) (by omega) (by omega) (by omega)
    hf (stored_start h) (firstResidual h hd) hs

end Ten

namespace Ten

def suite : List Pattern := [patK33, patTetra, patTri, patMiss, pat8x5, pat9x52, pat9x73, pat9x85, pat9x88, pat9x126, pat9x130, pat9x153, pat9x175, pat10x10, pat10x12]

/- Each leaf carries a pattern number and a list of vertices, encoded in base 16.
   The two tables only suggest which obstruction to test. No property of either
   table is assumed, since the chosen witness is checked on the actual graph. -/
private def offsets : List ℕ := [
    0x41002f00000003000b00010016001300030000010700020055001a000f0012000e000f0004000d00a6000100050008017200f50044000100010000005a0028000200240013000a001200320003000201b60068000700e20008004500200001007c000300270036000000020002003a003901a0001b001b005c000e00660075000300050001004900080000002e000005410001000000490008000000070000002f007b00570036000001050004003e00b5002a000a001e00e8002f0060000200b5001d000000600001000100180016000e002a0003000d0001003a008e00000005006900000003000100040001015e00050002002b000c0008009a00020018,
    0x110003000d0007005a0004000100110001003101870002000300020017000b0000001f00020028003800130023000d00010004000b0001000d0015000600010001000000010091003f003c000200010008001500020151000f00fa00010141000100000007001901ca000e00020001001b000c004d000602e300050001000f000b0016003e0011000000350021000d0005001c001f00c2004a001d000000060001004300c600450001000800080000001d002a0011011301a6000b00030017000a000300040000014a003f0000006c00370231005a00050003000e001900d7000000560004000f004f0005000000ea000a00000004002b0002002600080008,
    0x500040004000000bb0001000f0000000702850003003e0034007a0008002c00390005000000b900000002000800000000008f00130004000a00790183009e010c0001000a004a007a000000020004000b00090004000300110014000e000f0025002d0016004d0006000000060002001c00a400000000000500700009000d001000260001001000000010000900180003003b000000120000001300300000000500870004000000270003000f000200110001000101790001000a00000015001500010000001300190076038200070000002b000a0020004500000003000c00380060002100050000002c0028000000000037006700050009000000290016,
    0xb0010004400080002000a00040098017e000f00560020005f001f000f013900010016000a00240048000d001c001c0018016a0000001f000d000000050057000200000002000400220008005d0008000500000002000000000022009e00010004002b0002008600010007001a001300060005000200030006000b00040012004e003f00000000001600250004002e0047000e00350007000a0017000800040000001d00410001014b0056005c00cf000b00010000000a006600030065000800030081002900000008001d001f00170091007e000a0013000200020061004a001700190057000200000005005a000000000197002d000d000c0058002a0013,
    0xb7000f0000001b0010003500000003003300e600e700360017000800130002001700670002000000dd00090000006600000001000000040000000801a10000006b00c9001d0004003f00040030000800450002000e0011005c001e00030024000a0036000200010033002200310002010c004300010002000b004e00070004000e00010036000d000700250000000700040018006000f70006005c000a00d000080031000e0002000100160000005e003d000101620005000200000009010b002e00050005003900910011000e005f0002002c004d000100110024000300010006005d000b00000023000200040006000f000400030015000f000300010032,
    0x1006c0000000d0000005300110000004a00000002006b001a0039003a000900650049000c0036011c001f0020003e005f00170010003b0002000700230007022b00460020001b0074001000d3000d002900550012000a00080067000a000200000002000f001e000500a7000000f4004f00270020002a0007009c00150005001900050008000a0014000200000001001100550000003b000e002c00140209006900b00000000700ea008d005200070001001600020024003600040004000800000005004900020029001b003a000301690000000d000300000000000100170035000c00200002001b001c02260038003f000201470007001b00b300010082,
    0xf01280012003e0332000201150045009c0001000a0005000200240000001a0005000c0003000100150000000300130006000f0000004d0019000100270000001500a700790007018d000d0011008001f80000000c0014002b0001000d035c000c00040004012e00f4003200040000000d00200007002600b8000400130001011a00000002007c00750029004800690005007c0007000100140022000c003b000c002a000400010009000000060024001800000023015700050010000200160000000b002d000400000000000c0050000c0010000a010d00130004001c0005000900000177000600080000010000000000000000d7008b0003004f000b,
    0xa0010000100ea0014000100050140008f00310001008500170000001b0005002b000701ab0059000f004400020022000a000101100000002a00010057005400460002000a00af0019002c000d000000190010000100010156000000010064000b005e000400fa00080001003c000400000046035900c3000000a6001f0000006d0000001900100012002f001f001800040003000c00020007000f017c00270002001a001100010002000b000d0003004300290023000100020005003a000000090016000a00fb002500080260000400620023010100b90138009100a700000006000200a20009005b000f000500030050002000ad00000005000000000024,
    0x18000900400002000b005400020007000100660134004f00320097006f000700020006000c0000007f000000150074001a00cb0062002500680002000000170042008300210030001500090005000000460073006f000100050071008d0014001a0016000200690004000d0006004b0004000c00030048001600210001000e000f00040007001600270000002b0000003c00170019000000080015005b00b300140008006a000800010018000d00010014000000000077002100020004009a00580020002900010004000100050061011a001a000400770018000200040008002d000b00040001005e000002d200780004012e001e01370017005200010000,
    0x1000201b6002b000d000800030009000400040001000a007f000a00030001000b002601130043003b0001002c00050005000200150002000b00200073004100120127007f000c00e700120007005200030002001500010001002c000d004e001000020005001000cc0014005f0000000f0024017b002100f6002d00140002000200020009001900050001000000830008004500010014000f00680002006900ac000d000d0000000901020074000e0090000300c5002f0002000300000005006b000700290002002a00370005000c0008000d003e0002000000060074000000a80007007f0009003b00020138000a005000010012001b00030033000500b0,
    0x4e00ab0006000f002400050012001f000a00000002000d001600040001000b005e006a002500000000000c002c000501da000e00190018000b0063000500a7000100000016000a00c2002c009e01040009000b00090008001d00060000003e00450022006f000300000030000800060000003e001c0037004100200026002e00000030006300350052000100040047014d006800380001000000090000001b001b001f0005016f000b003600080038007d00040008003500040004006800570027000700d70011000d004b00070000000f00730061012c000700080012000000e8000200030000002c00230008002e0000006700140013008100230032000e,
    0x1000d000c009c00070007006500da00080012000b000c0003000c009100010118001b0090000a000201270002000e00060002002300040006001a00340006000500060000002d002a00060002005e000600250063008d004900dc0002003a00d400220000000a00040001004c00050008005c000b0045004e00780010024f00030032004500030004000700260004001a00140011001000330013000900ac00380005007e000b001e0001001d0014000000010002005101b100370019003c001500aa0000002a00140098001a000c000c00000000001800000023004a00ce00000000003801f9009700040009002501360000011f000400e90008004a0021,
    0x90001001d00030003000000020005000e00820008000900490007000c005c000000780008008301640017000000000002008d00390005000100140052000e000c00010016000001110001001000070044000e00480020004a000c000300180041001b0003000000d8000e00250005000e0010000800010002000a004a001c000a0095000200890028002c0021000500100019010900e0001800020010000000180002008f0001003e000a0059001600260024001a0012001900020014001000050032000100060002000c0003002a000600000000000400020098000000040014000a010d00d5002400b0003b00050000002c001d034a0123001d00160203,
    0x1a000f0022000e000100050021000d002500040004003a000b001c003000020005000000000082000d000100000099000100e5000700090001000c00a6000100080006001a00e4004c0007004a000d00090003001d00060024006e0007005d00010002000e001000070004000a00080019002000030001000d0000000a00ce0000000700970014000600010001001d0002000400320002003e000400320000000d00310019002e00830011003600180010000000530000002a00060000000f000200440007000000020007007a000f000000420005000800160031014500a00054001b001300070089001100120013001d004000d30052001a0073003f0070,
    0x100e50021004900360000000000970000000000b70021001600600028000d000100a8000200190005000b00c5003701190009000600110000000e00030005001100140018005a001a00000000000500280000003b0004000504cb00010004000d0002001600790184000300800055000600b100100003000e007100250007002d00c800610011000c008400fc00000000000100000003000000000000000100040001003e000000050000003000560056015a002b000e0010003a001500600004000a0004000200370000006d00190004003a001b00020006004e00360017001f002d004e00000047004800710000011b0010000000240010007600000000,
    0x3a0031013300470039000000070009001d0002000600cf00ec0047002a000200000000001f0013007e0000]

private def embeddings : List ℕ := [
    0x53261000000042187000000065182000000062173000000076132000000073251000000043261000000053187000000054162000000065187000000052173000000054162000000063271000000000000000000000000000000053162000000062187000000063251000000063182000000043251000000000000000000043291000000064132000000063241000000004216001000054186000000000000000000054281000000065132000000000328101000076143000000076498000000062143000000043281000000076241000000043261000000072183000000000000000000054132000000065132000000062173000000000000000000000000000000003107201000000000000000000000000000073241000000006203102000064231000000032154000000032184000000000000000000000437501000053172000000043182000000000000000000000000000000043281000000065173000000000000000000053182000000065497000000043182000000075183000000054172000000000000000000043152000000043182000000064152000000042153000000054162000000064193000000043291000000000948101000074162000000043172000000062143000000083142000000000000000000053281000000065281000000065498000000000319801000043251000000062173000000054391000000000000000000076143000000043152000000000000000000065132000000000000000000000000000000063198000000000000000000074153000000065132000000000000000000042173000000000000000000074162000000073241000000073251000000065241000000000000000000000000000000065231000000032154000000054132000000052143000000052143000000054132000000084152000000065387200000043176000000065231000000052173000000043152000000000000000000054192000000064187000000043165000000064281000000053241000000072143000000073182000000054321000000072143000,
    0x65197000000043152000000043251000000062143000000053182000000043251000000084376000000063295000000074152000000073251000000043172000000072143000000076143000000074163000000054381000000053274000000062143000000054132000000064152000000053172000000064183000000062143000000063152000000032154000000043261000000063172000000063182000000065132000000000000000000074182000000063295000000054187000000053261000000065421000000064321000000043261000000075183000000032187000000054261000000074163000000072154000000052173000000083142000000043152000000054182000000043261000000054182000000054162000000065132000000043281000000054321000000063198000000043251000000053172000000054182000000052143000000054261000000043281000000043281000000043152000000052163000000042173000000053172000000065142000000043261000000054321000000052163000000054321000000063154000000000529701000054172000000000958701000001308701000053182000000065182000000043251000000042185000000000000000000063172000000076132000000053281000000043291000000004103201000065187000000064198000000000000000000032154000000000658701000053281000000043281000000086243000000004103201000054182000000053172000000000000000000032165000000043261000000065187000000054381000000075296000000063172000000076241000000074152000000054381000000043162000000004103201000043291000000032154000000053172000000043251000000054172000000032154000000062173000000053172000000043182000000062143000000054132000000000000000000074152000000065172000000001328601000053172000000063241000000053172000000004105301000000000000000076183000,
    0x65231000000043251000000043152000000043162000000053182000000064251000000076395000000086243000000043271000000083152000000054192000000065421000000000968701000064291000000065132000000032154000000065283000000065174000000064183000000074152000000000000000000074183000000073281000000053182000000043251000000032154000000065142000000054281000000053186000000053162000000054391000000052143000000000318701000032165000000043291000000054261000000053281000000043162000000000418701000042173000000043182000000064382000000043251000000043251000000042153000000000000000000054187000000076254000000075183000000063172000000000736501000087143000000065198000000042173000000082143000000043291000000000218701000074396000000062173000000065491000000076184000000054281000000065132000000043281000000054321000000054182000000062143000000043291000000000000000000065132000000065487000000064172000000054261000000054281000000082154000000043182000000064251000000083241000000065198000000052163000000042173000000000000000000054132000000043251000000043261000000001326001000063251000000063241000000043172000000043281000000053197000000052173000000054172000000064132000000043251000000076143000000053281000000001206501000054132000000082165000000062143000000043152000000076184000000076143000000065281000000052143000000065241000000052143000000001206501000063152000000001406501000053182000000054132000000032198000000065281000000054371000000043251000000082164000000054187000000072143000000064395000000063281000000072143000000076143000000063271000000054361000000043291000000000000000,
    0x76231000000053281000000065184000000054192000000000659801000000318701000065231000000042153000000032165000000043152000000054132000000043261000000053172000000053172000000064391000000042153000000063152000000000318601000043271000000004302101000052173000000065271000000053142000000000418701000042175000000074132000000054176000000032174000000001306401000065184000000043291000000043261000000054132000000074351000000054162000000062173000000032187000000075183000000073182000000082153000000053182000000043251000000054132000000003607501000043281000000073142000000052173000000032164000000063281000000032165000000065182000000053281000000062187000000052173000000064251000000043281000000000659801000063152000000042175000000064398000000043271000000062143000000086241000000073142000000000000000000054321000000063241000000065174000000064281000000054182000000043261000000073251000000043182000000063142000000053241000000001407601000053241000000043251000000062173000000043251000000043251000000043281000000063241000000054162000000043261000000053281000000064197000000000958101000053271000000062143000000042153000000062183000000073261000000064132000000054361000000043152000000004206101000053172000000000000000000074132000000002306501000082154000000072143000000087243000000072143000000054321000000043162000000074152000000062187000000054321000000064183000000043165000000043291000000043152000000063241000000065142000000064251000000054391000000065132000000065187000000004103201000043152000000032198000000043182000000043152000000054321000000062187000000065182000,
    0x918701000000000000000072143000000074132000000054162000000053172000000000428501000082153000000074295000000032154000000043281000000065174000000075263000000064172000000043172000000064152000000000958101000043152000000032154000000073264000000042153000000054231000000065198000000073186000000043182000000043152000000074152000000052143000000074132000000065187000000042175000000000000000000053172000000001307501000043281000000083172000000053172000000064187000000032165000000064251000000053182000000000218601000087132000000043261000000073165000000003206401000054162000000042153000000043251000000043281000000065142000000042175000000054396000000043172000000087643000000073152000000043271000000052173000000062143000000054192000000073261000000054162000000053271000000001206501000065182000000043261000000074283100000054132000000032187000000063152000000053182000000043261000000063182000000065281000000054276000000082165000000000328101000063142000000043271000000064152000000064291000000076295000000042173000000053172000000075283000000065182000000043291000000053241000000074162000000073251000000063182000000001407601000064321000000074132000000062187000000043261000000043187000000062143000000063274000000064182000000065173000000065132000000053241000000043271000000054187000000065284000000043261000000042187000000043172000000063172000000064132000000054172000000083275100000000000000000054132000000076184000000053271000000065491000000064231000000043162000000043271000000043172000000043271000000000547601000043251000000002107301000074152000000043291000,
    0x76154000000054391000000043187000000072143000000084296100000000000000000043261000000000328101000076132000000043271000000043281000000054321000000000000000000065142000000073241000000000328101000062153000000053172000000085132000000075142000000076132000000054162000000054371000000076184000000054182000000043251000000073251000000000537601000043275000000065132000087654321007000073198000000043261000000074132000000000000000000073152000000042153000000065421000000063172000000001204301000054162000000075163000000064291000000052143000000002306501000054182000000054321000000042175000000054182000000065187000000053142000000062174000000083142000000054321000000000918701000087163000000065391000000063172000000054192000000073261000000043172000000053172000000043275000000043261000000053281000000054271000000065132000000065182000000065291000000076598000000054162000000043261000000065132000000073251000000074132000000063142000000052143000000001756001000006302101000054381000000043281000000063142000000062187000000043251000000065193000000043152000000064281000000053182000000000218701000054132000000043172000000074162000000075132000000053172000000043251000000000328101000053241000000064132000000053271000000074132000000000746501000075142000000076395000000032184000000054182000000064132000000053241000000062173000000073182000000001307401000004203101000065173000000004103201000053241000000043271000000042153000000054192000000000000000000072163000000065132000000043251000000054371000000065142000000062198000000001205401000063281000000054182000000054192000,
    0x7215300000006518700000004326100000005328100000000042810100006317200000000021850100006513200000006418700000007413200000007415200000006413200000008416500000008625100000004328100000006214300000007413200000005438100000006542100076985432010d000065241000000043281000000087496100000064182000000073152000000084152000000001205401000073162000000005203101000054132000000062143000000054172000000001205401000053172000000073281000000001407601000062143000000065283000000065132000000063172000000043172000000042173000000064187000000064391000000005302101000073241000000054162000000053162000000065498000000000538601000065132000000054281000000052173000000000538101000054281000000074132000000073251000000032184000000043281000000065341000000053281000000053198000000054162000000043251000000054321000000087241000000083402103000073198000000005317001000042153000000032154000000032165000000064183000000053291000000054172000000072153000000054281000000065182000000074285000000076231000000043281000000043281000000043251000000053241000000062173000000065184000000074162000000043165000000001406501000072143000000063142000000052176000000043172000000054281000000062187000000084165000000052143000000043152000000000000000000063281000000076184000000053142000000052173000000005103201000074153000000074132000000003107201000064192000000054192000000054162000000042153000000065172000000003105401000043251000000076498000000053241000000054391000000054182000000074132000000065183000000042165000000053162000000042187000000032187000000042153000000043172000000064251000000064231000,
    0x43152000000052143000000064285000000043162000000032154000000053271000000062173000000062173000000043291000000063241000000064132000000043281000000084365000000076184000000086251000000076283000000074152000000042175000000065132000000054132000000054231000000065192000000076351000000054271000000043271000000054132000000054132000000084376100000042185000000043271000000043281000000043281000000053271000000053241000000076284000000076231000000054231000000004302101087624153008000043271000000065193000000075241000000043251000000076598000000043172000000075162000000062153000000053281000000043271000000064281000000032185000000065182000000043291000000043291000000043281000000063281000000032154000000042183000000043281000000042173000000062153000000042165000000064187000000043261000000053182000000063152000000073164000000032165000000032154000000053182000000053182000000072183000000053172000000043251000000065271000000065271000000076142000000065183000000072143000000042185000000064182000000053241000000043251000000072143000000065183000000052143000000074182000000043291000000006402101000054192000000086397200000084392100000005203101000043152000000053281000000064182000084725063107000042173000000065231000000054291000000052143000000073241000000063271000000065187000000065182000000043182000000073241000000043182000000065132000000064187000000043152000000062143000000001608401000063182000000062183000000062183000000005306201000075496000000064132000000052187000000001206501000054162000000032187000000053142000000083142000000063152000000053162000000074132000,
    0x8415200000005316200000004325100000004329100000007624100000000000000000007328600000003216500000004325100000004218300000003218400000007415200000000000000000005432100000004317200000006214300000007416200000005218300000009768540000003218600000004328100000000000000000000000000000005428100000004318200000005317600000006415200000000000000000004217500000004329100000006523100000005317200000004328100000000000000000006518400000000000000000004217500000007413200000007439600000000000000000004318200000005418200000006214300000004329100000005428100000000000000000000520310100006519300000006324100000007318200000005437100000000120650100005328100000004317200000000130640100000000000000005316200000005324100000008216500000007318200000007518200000006518700000006217300000005428100000005439100000000000000000005417200000003217600000005328100000005329100000004325100000008315200000000000000000006218700000007215300000005418700000004325100000006438100000006513200000000410530100000031970100007324100000000000000000005318200000005329100000004215300007586321400b000064271000000053241000000054187000000053172000000054132000000064281000000043197000000042187000000063152000000052143000000054132000000065182000000054271000000074183000000053271000000073251000000065132000000072143000000043291000000064281000000000000000000054132000000053182000000000000000000054132000000062187000000083165000000053182000000065184000000000328101000062143000000083274000000064231000000054172000000001407501000054381000000054381000000065291000000054321000000054261000000006203101,
    0x43281000000032187000000054321000000054231000000064321000000052143000000000000000000000918701000063241000000054192000000072154000000001756001000042173000000074183000000054132000000075384000000054187000000064291000000004103201000076132000000054261000000073198000000042165000000065193000000000000000000076182000000065132000000074132000000000000000000043261000000000000000000002105401000072143000000042183000000043281000000054271000000065132000000032187000000072143000000086475200000043291000000062143000000065173000000043291000000076231000000075184000000052183000000003607401000065381000000000000000000000318701000063187000000000000000000054376000000063142000000062143000000053281000000054162000000054192000000065498000000000218701000054182000000043271000000043176000000053182000000000000000000001308701000002607401000054321000000098264100000074162000000000000000000001306401000054321000000054132000000043291000000052173000000054132000000005104201000001307501000054391000000042187000000065172000000054132000000074163000000043251000000043172000000065293000000064183000000053261000000075132000000054381000000063241000000074132000000043271000000054321000000054381000000032174000000074132000000076184000000043182000000065498000000076598000000000000000000043261000000054182000000043172000000087143000000064187000000006214002000065491000000053281000000043172000000000000000000074132000000000000000000083275000000006203101000065421000000032174000000054371000000054387000000000000000000054187000000053172000000053142000000073284000,
    0x43251000000043281000000053172000000065192000000064132000000054391000000053142000000065182000000065142000000074132000000064132000000054192000000032185000000043291000000053172000000072153000000076351000000000000000000043152000000087342000000083176000000053264000000043152000000042165000000054132000000042165000000074132000000053172000000073251000000054371000000000000000000076132000000000000000000082163000000032187000000043281000000052176000000062153000000064187000000054321000000065491000000043251000000043176000000065142000000072184000000000000000000053241000000043291000000043281000000074132000000000000000000000000000000000000000000000000000000086274100000064152000000000000000000000000000000076142000000043261000000076154000000062143000000043251000000074132000000064132000000065183000000054132000000065132000000043271000000043281000000000000000000062173000000073284000000043261000000000219801000065284000000074162000000000000000000054132000000054192000000063172000000000000000000054132000000063172000000065132000000053182000000065193000000043291000000072153000000001205401000000000000000064193000000065241000000054381000000032154000000053182000000074132000000052143000000072143000000043152000000054387000000063241000000053172000000076153000000053271000000065421000000032187000000043251000000032154000000073261000000043261000000002107301000065182000000076431000000054132000000000968701000065142000000083164000000054187000000054321000000065182000000054371000000000000000000000000000000075132000000063182000,
    0x54162000000075284000000074162000000074132000000087154000000054162000000043251000000042165000000043281000000032187000000001207401000054132000000053172000000052173000000042165000000054296000000054132000000001205401000000538601000054321000000074183000000053241000000084163000000064152000000074153000000064187000000076132000000053186000000054396000000053198000000065174000000063281000000054396000000001205401000075182000000054182000000043251000000064172000000064381000000053241000000000549701000073281000000074396000000065391000000053182000000054391000000042173000000043172000000054192000000043251000000053241000000042165000000032154000000054281000000072143000000076183000000074183000000074132000000000000000000054391000000075142000000054172000000000000000000072143000000000000000000004103201000072143000000053281000000054321000000074162000000032175000000064231000000054321000000053172000000043291000000065321000000052173000000042165000000000000000000053241000000042153000000043281000000054391000000084152000000054182000000043291000000063182000000043251000000062143000000043281000000008623001000043281000000043172000000065132000000063172000000001406501000074382000000042187000000043187000000054132000000054281000000042165000000043271000000054132000000054182000000063197000000063172000000054321000000001205401000043152000000043172000000062183000000063271000000042173000000063241000000001406501000043271000000087154000000062183000000032184000000042173000000000000000000043271000000042198000000000000000000053182000000065187000000000000000,
    0x43162000000065281000000042185000000076184000000043251000000064381000000076284000000043281000000032187000000065132000000062143000000043271000000065132000000053142000000043251000000043281000000063172000000064172000000043281000000043261000000074132000000032165000000054321000000076143000000054132000000054182000000074132000000065381000000087465200000043287000000053241000000032165000000043152000000054271000000042173000000054382000000073281000000074162000000053182000000000000000000053162000000054162000000053182000000043182000000064391000000000000000000072143000000043251000000064152000000064382000000072183000000065271000000063251000000054182000000054162000000042165000000000218501000043271000000001406501000064132000000000000000000002317501000084132000000052143000000054132000000043152000000073241000000054172000000065142000000054321000000052143000000042175000000073241000000064183000000000318601000053281000000064173000000097386100000043251000000065182000000054132000000043182000000052173000000064132000000043152000000053172000000065341000000001205401000042165000000054381000000043276000000075182000000065182000000063187000000082154000000054281000000083261000000053241000000043281000000053271000000064132000000053271000000043152000000065187000000043291000000064132000000098375100000000000000000052183000000043261000000082154000000043281000000043172000000064251000000043275000000043187000000000000000000087251000000000918701000063281000000053172000000076398000000042173000000032154000000000000000000043182000000074153000000062153000,
    0x64132000000043261000000062187000000052143000000064321000000043186000000074152000000054321000000064182000000054162000000054271000000043281000000043251000000043172000000000746501000000538101000043271000000076395000000074153000000076143000000043271000000075132000000074132000000052163000000032154000000053281000000032184000000001205401000043261000000054381000000053281000000054172000000064152000000063175000000043271000000064187000000065487000000032154000000043281000000053182000000054381000000000318701000076598000000054386000000054261000000054172000000043251000000043251000000054132000000043182000000043271000000043152000000032187000086735142007000063172000000054192000000053241000000072143000000054192000000043251000000076184000000076184000000073152000000054321000000043281000000032174000000054182000000054321000000043182000000053142000000054281000000073261000000052173000000054132000000065173000000054281000000052143000000001406501000053241000000002106401000000958101000075143000000043251000000054132000000076132000000005302101000064187000000072153000000043175000000053264100000063241000000000548601000073186000000098576100000000918701000043287000000054132000000052187000000075183000000054132000000065173000000072154000000053261000000076498000000043251000000032154000000000746501000043281000000053182000000043182000000043152000000072183000000043275000000063281000000074281000000002607401000043276000000083254000000074162000000002106401000043162000000054371000000042175000000064351000000043162000000063182000000042165000000043251000,
    0x42185000000076183000000042187000000054182000000054381000000043291000000065172000000043185000000065321000000054291000000000958101000043182000000004203101000064182000000074132000000054132000000065142000000043251000000032184000000076154000000000418701000053274000000053281000000053172000000064321000000087251000000074162000000054132000000065172000000073186000000087231000000032154000000073281000000032154000000001205401000043172000000065132000000065231000000054261000000043261000000052143000000083241000000062174000000076143000000054391000000064132000000064283000000064132000000063241000000043291000000054172000000063142000000004103201000098576100000054371000000074251000000053281000000000219801000054172000000076142000000032184000000087132000000054291000000032154000000054381000000043251000000072184000000062173000000065132000000063182000000065284000000062187000000054182000000053176000000052173000000053162000000042183000000076584000000074132000000032154000000065271000000054132000000063152000000064187000000064187000000064398000000054321000000043281000000063291000000072183000000065271000000053172000000032187000000053198000000063142000000043281000000064197000000043172000000003107201000054281000000065182000000063251000000043265000000063241000000065491000000062173000000032154000000003106201000043251000000064251000000054281000000073198000000065497000000054281000000062143000000042175000000054132000000065182000000064398000000087132000000043251000000073261000000074286000000043281000000053281000000003105401000054132000000065183000,
    0x74132000000032175000000076395000000043172000000062153000000004203101000054321000000053172000000000968701000052173000000043281000000065321000000087132000000054261000000074152000000075132000000054132000000063182000000065173000000062143000000000426501000062174000000053261000000063182000000043281000000002317501000052183000000065182000000084276100000043271000000083251000000053261000000005203101000073284100000054162000000043251000000052183000000054132000000053172000000054182000000076142000000053172000000063182000000065132000000043251000000064172000000052173000000063172000000054132000000065271000000000428601000054281000000062143000000062173000000043152000000054182000000064387000000063241000000043261000000065183000000065241000000043251000000074132000000043152000000043261000000043261000000072153000000076132000000083142000000054271000000063251000000065321000000063152000000065184000000076184000000052143000000054132000000054132000000053261000000074183000000053241000000043152000000054182000000084392100000052176000000001207401000042185000000062173000000065281000000087143000000054182000000083251000000063251000000043187000000082153000000072143000000001205401000042173000000053142000000032175000000063291000000000427501000087143000000000649801000074183000000043281000000065182000000001406501000053172000000054182000000042185000000063281000000064132000000053271000000064231000000064183000000052143000000074162000000063241000000074386000000043261000000074152000000063291000000053271000000043281000000074132000000054172000000054182000,
    0x54291000000043251000000054162000000000216501000053241000000043152000000042173000000086143000000043261000000072153000000054192000000064132000000074132000000054281000000098675400000062175000000063251000000074182000000000317601000062173000000032175000000054192000000063172000000032187000000085204103000083162000000043271000000087132000000043291000000054281000000065421000000065182000000052176000000074132000000072198000000064132000000064187000000052173000000074153000000075163000000054281000000054132000000004105301000063281000000073182000000062143000000043152000000073152000000043251000000042165000000065142000000074132000000074132000000043251000000062143000000006302101000063241000000086375100000076193000000043172000000032154000000054172000000042173000000042176000000005216002000075183000000042173000000065174000000075184000000043172000000004103201000032186000000072143000000054192000000054182000000054132000000076495000000087231000000054396000000053241000000064172000000063281000000063251000000054281000000063251000087654321009000065132000000063251000000054132000000075142000000063251000000043261000000000538601000065132000000043182000000063251000000054132000000054281000000006302101000065132000000075364000000042173000000053182000000065182000000043251000000043291000000043271000000054176000000043152000000043291000000063295000000076598000000043182000000043271000000076184000000074182000000076382000000065198000000065392000000072143000000054381000000053274000000065391000000043261000000076143000000063142000000043182000000072185000,
    0x76142000000063241000000043261000000064187000000064182000000043165000000054261000000065392000000063182000000054162000000083274100000064381000000087153000000072183000000076154000000000218601000054271000000043172000000054321000000054396000000000548601000064321000000053172000000043261000000004105301000043251000000065172000000063172000000054162000000054132000000063187000000032187000000074132000000062173000000074162000000042165000000076132000000054321000000000217601000065391000000032154000000043251000000063281000000000427501000043271000000054231000000003206401000002107301000054281000000062183000000053182000000043182000000064172000000043281000000043271000000043251000000043291000000063182000000065132000000043182000000075132000000042165000000043172000000074132000000005103201000054391000000085263100000053284000000065132000000042183000000042187000000083251000000000418701000001406501000053186000000001406501000042173000000000769801000063241000000043281000000063241000000063197000000043281000000075132000000001207401000084162000000043162000000074132000000043281000000075396000000054132000000043182000000043172000000001205401000043281000000054396000000063241000000054132000000052173000000063182000000063251000000062184000000043291000000053281000000004105301000065497000000032154000000072164000000082143000000065132000000042153000000053162000000076251000000065192000000064281000000063251000000072154000000043251000000062187000000042165000000074182000000043261000000053264000000054192000000065174000000054192000000054397000000062183000,
    0x53182000000032154000000074162000000054182000000054132000000065271000000082154000000065182000000032175000000001605401000004103201000053172000000043152000000004103201000043291000000075183000000043281000000043261000000076184000000063251000000053182000000004103201000043271000000043251000000062143000000063251000000032185000000032184000000042187000000054192000000004203101000063241000000053172000000073241000000001205401000064321000000064187000000065174000000043175000000004103201000043251000000043291000000062187000000043251000000075132000000001207401000065132000000000318701000053271000000054182000000054132000000074361000000000328101000054271000000054132000000064372000000053186000000043271000000072154000000073241000000075183000000054321000000072143000000064183000000062153000000054391000000072143000000063187000000062143000000073261000000065184000000000548101000005302101000004103201000053172000000054192000000076182000000064281000000062183000000063241000000054132000000052173000000064132000000001426001000064321000000000218501000054261000000062143000000052173000000054132000000054361000000052143000000054291000000065271000000043251000000053241000000052143000000043182000000063142000000074132000000054132000000043502103000042187000000065182000000053172000000004103201000004103201000065241000000043251000000062143000000001205401000073254000000052143000000054132000000053172000000065192000000053187000000085164000000063172000000054182000000043187000000043281000000043281000000076254000000064132000000004103201000043271000000063241000,
    0x65182000000065172000000053182000000063182000000073241000000087392100000074132000000095283100000053142000000064382000000084153000000043251000000054361000000064231000000053172000000000218701000053172000000053281000000004206101000062173000000064183000000065193000000043281000000054132000000004302101000043251000000001205401000052143000000043271000000001206501000043251000000065184000000074152000000001207401000072154000000065142000000032176000000043271000000087152000000074182000000065182000000043162000000054391000000043251000000073251000000042173000000076143000000053274000000065182000000063172000000072184000000003106401000062143000000002306501000000769801000054261000000065271000000054321000000054281000000065187000000042165000000043175000000054321000000042163000000043281000000043172000000064132000000032174000000064183000000053142000000001205401086724153007000064187000000065132000000065421000000063271000000076142000000052176000000072143000000004105301000043281000000062187000000054281000000054321000000072154000000063271000000053261000000043281000000004103201000043172000000052143000000054321000000052183000000063142000000032187000000054192000000043251000000065231000000043251000000043271000000002105401000042176000000064132000000065132000000043261000000042165000000000426501000054132000000043182000000043261000000063281000000065421000000043281000000043152000000062153000000043276000000043281000000087251000000064132000000043251000000086153000000043251000000073284000000001406501000032184000000054192000000054321000000053291000,
    0x54132000000032185000000000769801000076498000000072143000000000316501000043291000000054281000000065172000000075396000000004207301000054231000000076184000000065184000000043291000000053271000000086142000000054182000000043152000000043152000000083172000000054132000000043176000000032154000000065241000000054382000000043182000000065182000000062143000000054182000000072153000000075243000000054172000000076184000000063251000000043251000000043261000000054321000000054281000000076143000000000948101000076498000000032187000000032187000000043281000000053281000000072153000000054162000000042173000000076183000000054172000000054321000000043291000000054162000000063291000000001205401000063241000000065281000000043152000000054281000000001407501000052143000000032154000000072143000000063251000000004103201000043291000000007315002000065182000000053281000000054381000000072165000000043187000000062143000000042153000000054281000000065187000000054132000000052173000000083152000000083142000000064152000000083261000000054321000000043261000000063197000000064271000000073261000000065132000000032175000000065184000000000318701000053172000000054291000000065291000000032154000000053271000000053281000000064271000000053182000000004105301000043291000000065182000000063271000000054182000000075132000000042165000000073198000000000918701000043251000000054162000000043271000000043172000000063172000000001306401000032187000000053172000000043291000000054172000000074153000000054391000000054172000000076183000000042173000000063198000000043186000000054321000000074165000,
    0x8534210000006518200000004315200000004328100000000000000000005317200000004318200000007413200000005217300000000000000000006517200000008714200000006419800000007536400000006325100000007439800000006317200000005316200000000000000000000132700100006314200000004328100000005419200000004318200000008215300000000000000000004325100000000000000000008426500000006432100000000000000000005416200000000000000000007549600000006518300000000000000000000054870100007543200000000000000000004318200000007324100000007618400000006324100000003218500000000000000000004326100000005426100000005423100000006513200000006413200000005317200000005327100000007324100000005418200000006318200000007318500000005326400000000091870100007328400000004326100000006528100000004326100000006514200000009857610000005418200000006518200000000000000000007416200000005328100000005413200000006325100000000120740100006423100000000410320100005413200000000120740100004317200098764532100e000084152000000032154000000054271000000064132000000000000000000053186000000054321000000074251000000043182000000003206401000043271000000065432100000043261000000065173000000004103201000043271000000073285000000043271000000076154000000074382100000072198000000076295000000064132000000000000000000053182000000064398000000000000000000065132000000054261000000043251000000043172000000043152000000053281000000000746501000053182000000052173000000054187000000003214002000001306401000054361000000073261000000032187000000043251000000032184000000053182000000064187000000043261000000065231000000054386000000043182000,
    0x4103201000042173000000054321000000064321000000065498000000043152000000000000000000043165000087653412007000073251000000043261000000054186000000063172000000054192000000074386000000076254000000063241000000032175000000064382000000065342000000032185000000054371000000000000000000063241000000084162000000062143000000000000000000063241000000043251000000053162000000073281000000000000000000052183000000043182000000075142000000043251000000053271000000076241000000074132000000062173000000074132000000053182000000054132000000001507601000043165000000043281000000054182000000000000000000043271000000000000000000076143000000000000000000032154000000053281000000000000000000053172000000054291000000043261000000065241000000065174000000043176000000074281000000032154000000075183000000063152000000043182000000063284000000074183000000043271000000005203101000052173000000042153000000054132000000043281000000032154000000062143000000054321000000075362000000076251000000064193000000007213001000054192000000075162000000076241000000043281000000054281000000043281000000043261000000000000000000032154000000000918701000043271000000054132000000001207401000054381000000043152000000054132000000004103201000032165000000043281000000000000000000054192000000043281000000000000000000006203102000000318501000053182000000064193000000062183000000052143000000001704301000043251000000063281000000054391000000054182000000001205401000065182000000064152000000083172000000052143000000082143000000072154000000064182000000000000000000000317601000004103201000043281000000054132000,
    0x43291000000065392000000054182000000043261000000043152000000000328701000062173000000054162000000000918701000072143000000000218501000003107201000065498000000043281000000001205401000000428701000064251000000072198000000052143000000053172000000042186000000043261000000042173000000054192000000054371000000032176000000004103201000063187000000065182000000042176000000075162000000054391000000053281000000004105301000075143000000043261000000000000000000072154000000087143000000076152000000065182000000063152000000053264000000054192000000074132000000054281000000054172000000054321000000004103201000043281000000054321000000006204102000065173000000063241000000006103202000065132000000053186000000054371000000042173000000043281000000054281000000043271000000052143000000072143000000032185000000053187000000083274000000074132000000053162000000064132000000043162000000072143000000063241000000043182000000001206501000072183000000053172000000043165000000065198000000064132000000043261000000072153000000053172000000043291000000000000000000052186000000076395000000043291000000054321000000082154000000043261000000000000000000053281000000052173000000043261000000054396000000063182000000000000000000076132000000065132000000043251000000053182000000043172000000043281000000043291000000073241000000000319801000072143000000001407601000054396000000065491000000043182000000084132000000054321000000043281000000075164000000043152000000084162000000054271000000075462000000063182000000043251000000076142000000053281000000052143000000000000000000043291000,
    0x54132000000054132000000043271000000032154000000054132000000032154000000052143000000063172000000064187000000065281000000001308701000065142000000064153000000054192000000052173000000000000000000065184000000062187000000043152000000008312001000043291000000065421000000054261000000074285000000043182000000076142000000072185000000063251000000054192000000065281000000052143000000043182000000062174000000065132000000043261000000063241000000043187000000032184000000086574300000054321000000074132000068754213005000001207401000054182000000053172000000052143000000054192000000043271000000032165000000063251000000000000000000054132000000052173000000063172000000054182000000054176000000052143000000063187000000000428101000065132000000032154000000074251000000054281000000064187000000053186000000054162000000043152000000003217401000054231000000043152000000065182000000062143000000043172000000052143000000072184000000082153000000054132000000003217401000053271000000043281000000043152000000063241000000074132000000065183000000065184000000076284000000000000000000087496100000054361000000054291000000053172000000076241000000043281000000001326001000076132000000043276000000000000000000054381000000043271000000064187000000075182000000063172000000043186000000098275100000042836003000054182000000054271000000054321000000043281000000053281000000042173000000076143000000083142000000000318701000053182000000043152000000073241000000075143000000000000000000032154000000000000000000075132000000065184000000073198000000072143000000054182000000076154000000043281000,
    0x43281000000063152000000053172000000082143000000043291000000000000000000054162000000054321000000054321000000063172000000001205401000042183000000076598000000000000000000052173000000000000000000043172000000054182000000063291000000063241000000043152000000043281000000043152000000054321000000032185000000063198000000074132000000053271000000084153000000065498000000053281000000043251000000000000000000004103201000054182000000073182000000063152000000001205401000074182000000000000000000074132000000052143000000053172000000053281000000053182000000043261000000073241000000054391000000043152000000054182000000063182000000054321000000032154000000053281000000032154000000042187000000065231000000001205401000075183000000065291000000054321000000073152000000054132000000053142000000043261000000003106401000073152000000065193000000000000000000087154000000043152000087613254008000043182000000084153000000054132000000054182000000063295000000065392000000043281000000043152000000063251000000053281000000000418701000043165000000043281000000032174000000064132000000054261000000000000000000065183000000053281000000000000000000000316501000001206501000065392000000053182000000074283100000052173000000062173000000073182000000053172000000076184000000062153000000054321000000053182000000083162000000076385000000065231000000032154000000000000000000043271000000065182000000004867501000062143000000075183000000054182000000054361000000053162000000000000000000082143000000073251000000082143000000065198000000043261000000076193000000054132000000063172000000032165000,
    0x43172000000065321000000074152000000054321000000052183000000072165000000043182000000073251000000053291000000064351000000053281000000032154000000000218701000052143000000052143000087645231008000054172000000062173000000054182000000064291000000063291000000002306501000076143000000043281000000053162000000054321000000000958101000063241000000062173000000064251000000065182000000076193000000074398000000043162000000063172000000053261000000064372000000053172000000063287100000065391000000000427601000054162000000075283100000000968701000043281000000074132000000043186000000065283000000043162000000072143000000065241000000052143000000073261000000042173000000083152000000000000000000000000000000053197000000000000000000000000000000063175000000062183000000075164000000064132000000000318601000054132000000043281000000043152000000074361000000000000000000004103201000043152000000000000000000063241000000054192000000063295000000043152000000074182000000043152000000004203101000064291000000043291000000043182000000075142000000065182000000076193000000053182000000076295000000054182000000004103201000064321000000032165000000043281000000084026103000064281000000062153000000064381000000043261000000073286000000052143000000062143000000064187000000000000000000054231000000054172000000054172000000000000000000043182000000043172000000043271000000062143000000000000000000054192000000000000000000065231000000054281000000000000000000042185000000043291000000054391000000001205401000064281000000053281000000064231000000053284100000073152000000053271000000065184000,
    0x76395000000043152000000083142000000072183000000003217401000084173000000003206401000054182000000043261000000072153000000043152000000043152000000074152000000084162000000000000000000062187000000065183000000054182000000000000000000000000000000000000000000042186000000072143000000054321000000002307501000001705401000063251000000053182000000076254000000054172000000000000000000043261000000000418701000063182000000043261000000072163000000073241000000000769801000076284000000043172000000062173000000043291000000076294000000073285000000083176000000087496100000054182000000063142000000000428101000065183000000054391000000054132000000065498000000076295000000054321000000000000000000043182000000052173000000004103201000043251000000063241000000075162000000053241000000043281000000043182000000063241000000000000000000043182000000000000000000003206101000063241000000054192000000000000000000032174000000054321000000052143000000063198000000000328101000043281000000000000000000043251000000000000000000000000000000074381000000043291000000082153000000032165000000065182000000043182000000072154000000054182000000063142000000063152000000082154000000065491000000065271000000053182000000065231000000087254000000076231000000000438101000064132000000008312001000054386000000043182000000076153000000043271000000032165000000053271000000076293000000042165000000065187000000065183000000062183000000073241000000065321000000043291000000054321000000076241000000076143000000043152000000054192000000007213001000064321000000064351000000063275000000054261000000054321000,
    0x769801000000418701000074286000000054261000000054198000000054391000000043172000000054182000000065132000000074163000000064281000000063271000000004103201000062183000000043251000000065271000000087293100000032187000000054381000000063241000000074132000000052163000000083152000000054271000000065132000000074132000000042175000000054162000000082154000000000000000000054261000000054182000000032187000000073142000000043271000000083165000000073186000000072154000000054187000000000000000000042176000000000000000000000958101000065132000000072183000000054182000000064182000000065498000000053281000000065271000000073254000000054296000000054321000000054281000000053281000000065291000000042187000000074132000000073261000000074351000000043261000000054321000000032154000000043187000000075284000000043261000000054381000000042173000000073241000000032154000000065281000000054132000000065182000000018604203000054231000000076183000000004103201000072143000000054321000000076498000000053182000000053261000000065271000000053271000000063142000000065132000000043281000000054321000000043251000000098275100000004876501000076251000000000000000000074132000000073241000000043182000000062187000000063142000000053182000000081204303000043182000000074152000000054192000000032154000000052173000000032184000000064132000000054391000000064192000000063241000000054261000000054391000000032185000000063254100000065198000000082143000000083162000000074398100000004103201000001705401000063251000000062174000000064132000000053142000000043281000000032165000000053187000000000539801,
    0x73186000000043281000000053172000000063152000000003214002000000000000000073152000000063182000000032187000000032154000000082143000000065182000000054321000000065182000000043261000000073295000000075162000000076382000000065182000000084172000000063187000000072143000000053281000000043261000000073251000000043251000000054132000000000000000000098476100000054261000000065132000000000218701000073251000000004103201000043251000000000938101000054321000000043182000000075162000000054172000000054182000000054172000000065283000000063152000000054291000000063142000000043281000000065132000000032184000000076251000000065172000000053261000000054132000000054132000000076251000000064182000000065174000000065132000000062184000000076184000000003206101000000428601000054321000000063152000000083162000000043162000000042173000000053182000000063172000000043152000000062183000000043261000000065132000000053182000000076241000000032165000000043187000000053241000000005103201000065184000000075396000000043182000000043251000000064187000000000000000000054271000000073142000000074152000000072143000000075143000000043251000007654321004000005302101000002306501000053162000000043281000000042153000000043152000000052143000000064132000000064182000000073261000000083275000000054182000000062173000000073241000000043172000000073261000000000000000000052143000000064182000000053198000000073185000000064153000000054192000000063172000000082154000000054321000000073152000000053172000000054192000000052143000000065132000000063142000000063281000000065132000000053172000000000418701,
    0x43251000000043251000000043291000000042187000000000000000000074132000000065231000000063175000000032154000000054182000000042173000000000736501000065142000000043291000000054261000000043281000000053142000000042165000000032154000000043281000000000000000000073251000000000000000000054321000000000000000000001207601000002307501000043152000000000000000000053172000000043281000000062173000000000000000000000000000000000000000000043152000000054172000000053182000000073251000000053182000000076398000000073251000000063241000000000968701000003206401000064132000000084165000000054187000000054321000000053261000000063251000000063182000000043162000000062143000000065184000000073241000000043271000000054381000000054132000000063198000000065271000000062174000000073152000000043281000000054231000000063152000000054281000000053182000000063142000000043261000000052163000000032185000000000000000000000000000000000000000000043281000000065132000000075184000000054281000000064291000000053182000000000000000000062143000000032154000000054132000000043152000000063271000000043182000000053241000000004103201000074183000000053241000000043251000000073261000000000437601000000000000000062143000000074152000000005103201000074132000000072184000000032185000000000000000000043152000000065187000000063198000000084165000000054261000000043281000000000000000000042173000000000000000000052173000000043281000000074163000000072184000000043261000000043271000000032165000000043152000000004103201000032184000000076152000000043261000000064132000000076254000000000000000000032175000,
    0x42185000000053172000000032165000000000317601000043271000000073152000000043281000000000218701000065187000000043251000000073162000000063251000000000316501000076132000000001307501000065132000000054371000000000000000000062173000000054182000000001206501000043251000000043251000000042153000000002105301000053241000000000000000000000000000000000000000000000318701000043251000086745231007000000000000000004103201000054376000000000000000000065291000000074132000000064182000000082154000000065142000000000000000000074162000000064172000000063198000000000000000000065184000000064193000000000000000000004103201000074132000000076183000000062183000000043175000000000218601000043271000000065281000000053241000000043271000000054182000000064153000000043291000000076243000000062173000000043176000000053291000000000000000000064187000000076395000000065172000000000000000000064197000000043271000000054182000000053281000000054132000000042198000000032165000000000000000000076183000000054271000000043261000000054281000000076184000000074132000000076154000000052143000000032174000000053172000000001326001000065197000000065491000000074182000000053241000000032185000000043281000000043172000000000000000000062187000000042173000000043291000000062183000000043152000000054391000000043152000000000000000000032165000000000000000000065183000000064271000000062173000000054182000000053241000000076184000000053284000000063152000000000000000000063271000000043291000000000000000000054132000000000000000000054162000000053172000000043281000000087165000000054187000,
    0x76142000000054261000000054162000000076183000000053291000000063172000000032154000000054192000000043291000000054172000000032187000000001207401000000000000000083261000000053261000000065182000000043251000000043281000000076142000000074152000000075183000000054271000000054381000000054321000000062187000000000547601000003106201000032154000000076132000000000328701000063182000000043271000000073182000000000000000000000000000000053187000000043261000000054162000000074261000000073198000000000000000000000000000000042187000000054261000000072154000000003106401000043261000000043271000000063241000000074152000000062183000000075398000000043271000000032184000000064192000000000000000000000968701000054231000000042153000000043182000000063241000000063241000000054132000000075496000000043261000000053281000000053198000000001705401000001307601000000000000000065421000000072183000000043251000000073162000000000000000000000000000000054192000000000218701000043261000000054132000000032187000000076183000000000000000000053142000000054321000000054182000000073154000000063182000000043291000000043261000000074132000000032185000000000000000000000218701000000000000000042153000000004103201000053281000000074281000000000000000000043182000000083264000000054182000000054182000000000000000000065284000000000000000000000000000000053182000000063142000000065293000000054162000000064132000000000000000000054321000000052143000000053172000000054182000000065132000000073152000000076184000000032165000000065231000000064271000000000000000000043172000000032154000000000000000,
    0x43251000000073286100000072153000000062143000000074162000000043281000000065498000000054321000000001205401000005307201000063241000000083142000000004105301000054321000000053142000000076154000000043261000000062174000000053297000087463502107000074182000000000000000000065192000000032187000000054192000000054172000000073261000000043165000000065291000000043251000000053172000000064182000000043261000000043261000000054187000000074152000000073185000000000000000000001326001000063182000000042153000000054361000000074132000000054321000000000000000000000000000000043251000000000000000000000418701000064251000000005103201000043251000000042185000000042153000000064193000000001536001000064382000000054321000000000000000000000000000000000000000000001428601000000000000000043152000000083152000000052183000000076241000000053281000000043182000000000000000000054398000000065132000000000000000000000316501000063152000000062143000000073241000000054261000000076183000000053182000000063241000000072143000000065182000000053172000000062143000000052183000000042175000000043261000000065498000000053291000000042173000000065421000000043251000000083241000000052173000000042173000000043281000000083265000000032165000000053162000000054187000000065271000000063152000000043291000000063291000000043251000000083152000000054132000000054172000000054132000000003506201000072143000000076132000000065142000000052183000000074153000000043152000000042153000000054132000000062143000000063185000000043162000000053142000000042185000000043281000000054271000000065182000000043251000,
    0x65184000000065182000000043172000000065271000000053241000000004103201000043251000000065231000000065271000000004302101000043271000000074132000000062143000000043271000000000318601000063241000000000418701000063251000000042173000000063152000000032154000000054132000000043251000000001205401000043182000000062143000000064251000000000000000000043182000000032185000000000000000000032187000000043271000000064351000000065182000000001406501000064132000000043251000000063142000000086143000000053162000000032165000000042173000000032187000000053182000000043281000000001205401000065231000000087143000000065132000000043172000000074153000000054321000000072183000000053182000000043261000000043152000000043261000000072153000000076184000000006302101000073261000000043271000000001406201000063187000000054321000000042175000000000918701000054132000000064132000000075164000000053241000000054132000000053284000000043281000000042153000000000000000000053281000000053182000000064391000000072183000000054132000000087132000000043152000000001306501000076132000000073295000000052143000000008321001000065132000000054132000000054172000000000000000000063251000000076251000000053261000000074285000000043281000000063182000000054172000000076584000000053284100000042153000000043261000000054162000000064271000000032184000000074132000000073152000000062143000000052163000000001206501000054391000000054132000000062174000000076132000000082165000000054132000000054321000000032185000000032198000000043152000000053241000000053182000000063197000000043162000000062185000000052183000,
    0x54132000000053271000000063298000000062183000000054192000000043251000000073198000000054172000000054362100000075284000000053186000000064291000000043251000000065183000000062143000000032187000000053142000000072163000000062174000000054381000000043261000000076395000000043186000000000000000000054172000000075184000000000000000000074132000000076382000000054321000000064182000000052143000000032165000000000000000000054321000000054321000000065391000000065243000000072163000000043152000000043271000000076241000000000000000000063142000000063172000000075143000000043251000000000649801000000000000000053284000000043162000000054182000000043271000000032187000000000437601000073152000000065184000000073152000000073251000000064172000000072198000000054132000000064281000000072143000000000000000000062173000000064187000000000000000000000938101000002107301000000000000000032174000000073241000000062173000000000000000000084132000000000658701000076185000000002306501000001426001000076132000000064397000000001406501000054271000000001206401000042165000000053142000000064187000000000000000000064132000000032154000000001307501000043187000000001406501000007213001000000000000000002106401000032164000000053261000000000318501000082154000000084132000000072165000000063251000000064321000000053281000000054281000000052187000000000000000000063281000000043152000000043152000000043285000000043172000000000000000000054132000000043152000000065491000000000418701000043291000000075182000000065183000000000968701000086397200000054132000000043251000000063271000000053271000,
    0x4105301000054132000000043172000000065193000000054391000000054362100000052173000000065421000000032154000000000000000000065182000000053182000000006203101000074132000000000000000000043271000000072143000000004103201000084163000000063152000000073261000000062174000000074132000000086597400000054192000000065497000000076598000000065174000000000000000000000000000000098576100000063142000000053241000000042135003000043251000000053241000000065281000000043172000000053182000000000000000000054187000000054281000000054187000000000000000000062173000000074153000000000000000000054192000000086475200000054182000000053172000000001406501000005302101000052187000000054321000000032187000000064291000000053271000000043281000000073152000000065184000000052173000000073142000000001307501000063241000000053198000000000000000000072153000000053172000000063281000000032184000000074283100000000000000000042153000000062143000000074152000000062143000000032187000000073251000000087564300000043152000000063198000000000000000000065182000000053162000000054132000000002106501000064391000000054182000000063182000000064381000000084153000000043271000000065132000000053281000000074281000000053172000000063172000000084152000000043271000000065172000000053172000000000958101000054132000000043152000000054192000000062173000000043175000000065198000000063172000000043251000000054321000000043261000000063198000000053284100000054172000000063251000000000000000000053142000000043251000000083152000000076598000000075396000000065193000000076382000000063287000000063182000000043271000,
    0x75142000000054132000000000000000000053241000000054132000000042153000000043261000000042187000000000428101000053172000000053172000000083142000000043261000000043261000000072183000000002507601000054182000000032185000000065132000000043152000000063281000000054271000000043281000000054281000000000539801000032187000000086274100000075143000000054182000000074153000000074182000000065172000000054192000000032154000000076241000000000000000000063182000000084295100000065291000000075163000000064132000000064382000000072183000000075296000000043291000000043261000000054321000000062173000000076185000000002317501000054381000000076184000000001307401000052143000000076184000000076295000000087132000000073251000000076184000000042187000000053291000000063172000000064291000000063298000000063271000000062143000000073281000000062187000000063251000000073241000000072153000000042153000000053162000000043165000000065491000000043261000000076598400000000000000000043251000000043182000000065174000000054281000000073185000000043291000000043261000000074132000000063142000000072163000000063251000000043182000000054172000000064372000000001205401000076231000000074132000000054132000000043251000000000000000000043261000000052143000000032154000000053281000000043281000000054132000000053281000000043261000000032154000000065187000000054132000000043271000000054281000000043271000000065132000000065231000000053241000000042153000000062143000000000000000000054261000000087143000000065182000000064132000000043291000000065182000000052143000000065182000000054321000,
    0x87496100000000958701000000000000000065132000000032154000000004203101000000000000000076398200000065497000000063275000000053291000000054182000000053182000000053162000000042185000000043291000000042173000000065142000000053187000000043261000000065132000000054172000000000318701000053281000000001406501000065193000000053261000000054172000000043261000000000000000000043251000000054172000000004105301000043172000000054192000000043182000000073182000000043251000000053172000000063251000000054192000000065132000000053264000000054162000000042173000000000000000000054182000000072184000000072153000000072143000000072183000000076253000000043251000000072153000000087132000000063241000000084152000000063281000000065187000000000000000000000000000000062187000000074163000000000000000000000317601000000000000000054391000000076184000000063241000000074153000000074132000000076183000000000000000000043281000000063241000000054182000000052173000000043182000000052143000000054132000000062184000000054182000000065174000000062143000000074162000000065491000000053281000000043152000000054271000000076398000000062173000000083165000000063172000000043271000000074132000000072143000000000000000000054182000000001536001000000000000000000000000000052143000000054172000000083154000000065173000000065198000000000000000000000000000000073241000000000000000000000218701000054281000000065281000000032165000000043152000000074132000000042185000000043291000000003105401000000428101084736052107000074132000000000000000000054132000000054132000000043281000000065491000000054132000,
    0x428101000000000000000004105301000065132000000062143000000043261000000065172000000072143000000073162000000000918701000000000000000054182000000065271000000032154000000042185000000087132000000052183000000000000000000065391000000063251000000004215002000054192000000000000000000001206501000000000000000064153000000053271000000043281000000043172000000043261000000054132000000054261000000065182000000000000000000075142000000032185000000053182000000000000000000072143000000072185000000064187000000065271000000000538101000001407501000054162000000065231000000065182000000064391000000053241000000086143000000065482000000001208701000003607501000000000000000043281000000054172000000000000000000072183000000064381000000065193000000000000000000054192000000064321000000064183000000054281000000032184000000075198000000098576100000063182000000042153000000064153000000084276100000054182000000065172000000043251000000073251000000073185000000000318601000054132000000062174000000065183000000042165000000001205401000076183000000063172000000043165000000063271000000063182000000006302101000064281000000054182000000032154000000043152000000083162000000054172000000053162000000053182000000065421000000054281000000042173000000087132000000043251000000073261000000065187000000000000000000000000000000043251000000054321000000062173000000065182000000065132000000000000000000062173000000000000000000062143000000054132000000065281000000083271000000063172000000052173000000000438501000053284000000054321000000043251000000001208701000032187000000000968701000065491000,
    0x64231000000062183000000043182000000062175000000064321000000043182000000062183000000065192000000098576100000064193000000064291000000063241000000000000000000062153000000043261000000043182000000043281000000000547601000053261000000000000000000082154000000062143000000076183000000043251000000075132000000053241000000053182000000001406501000053271000000000000000000054162000000064187000000043281000000073251000000001205401000074152000000000000000000087654300000065182000000032186000000081305203000053271000000074132000000065392000000065184000000042165000000064381000000006318002000002104301000054132000000064271000000053281000000043251000000043281000000054182000000000548601000052173000000053182000000065193000000001328601000053281000000074296000000075263000000000000000000073281000000065174000000000000000000054132000000043182000000053281000000043291000000043182000000032175000000043251000000064391000000042173000000000426501000065192000000054321000000075184000000053182000000052187000000043182000000054281000000065182000000073286000000065132000000043251000000000000000000043251000000043152000000043281000000053142000000000000000000065421000000043182000000064182000000065421000000000000000000074163000000062143000000053172000000065182000000064182000000000000000000073261000000042187000000054321000000053241000000043172000000075142000000032184000000000000000000062183000000043271000000000000000000053271000000054132000000043261000000043291000000062173000000053271000000076142000000000000000000054391000000064187000000074132000000063271000,
    0x4218700000004327100000005438100000004317200000007415200000004327100000005416200000004217300000006418300000005317200000007418300000004215300000007214300000006314200000000000000000000321400200006217300000006214300000005328100000000000000000000000000000004326100000007413200000004325100000007514300000007618400000004328100000006518200000007523100000006513200000006215300008765432100a000000418701000063142000000063241000000054271000000043172000000000000000000000000000000075132000000000000000000000000000000054321000000065182000000043281000000000000000000053176000000052143000000075163000000062153000000054132000000065172000000043281000000043261000000043281000000002507601000000000000000042153000000001207401000054261000000065182000000053182000000000000000000054321000000052163000000053241000000064132000000054271000000062173000000065174000000063185000000065231000000002104301000065241000000042153000000043172000000054132000000000000000000043261000000072183000000083295100000073152000000073261000000043251000000053276000000005302101000043185000000043187000000043152000000043271000000053274000000082165000000064172000000062143000000043271000000043261000000054132000000000000000000065132000000054132000000054183000000052173000000062173000000043251000000074152000000065421000000000318501000054132000000053182000000054192000000000000000000043261000000053284000000064182000000072153000000065231000000074132000000076231000000054261000000053261000000083142000000054291000000054132000000074132000000064271000000054281000000000547601,
    0x43162000000074162000000000000000000000000000000043261000000054162000000074132000000053261000000000749801000052143000000054182000000043291000000065132000000032164000000001207401000001206501000073186000000052173000000064398000000065321000000063251000000065187000000087132000000062187000000072153000000001207401000074163000000054162000000043152000000043261000000032187000000076183000000054182000000053142000000043275000000032187000000082154000000065174000000063152000000072143000000075142000000076184000000053271000000053172000000054132000000042165000000054162000000054182000000053281000000053281000000000317601000064132000000062153000000053281000000043271000000054182000000073241000000054231000000000000000000053198000000043261000000075143000000052173000000063152000000043281000000052173000000054162000000003105401000065231000000042173000000086153000000032154000000065193000000000968701000063241000000002507301000073198000000000000000000000000000000076183000000054132000000000318701000054281000000043291000000043261000000054381000000032154000000062173000000043182000000062187000000052143000000064321000000064187000000001407601000063152000000053284100000043281000000043251000000065132000000065132000000054381000000005104301000043261000000054321000000043281000000083165000000064182000000063251000000054132000000074132000000072163000000000538101000053172000000073182000000065182000000053271000000065498000000000000000000076251000000076382000000063172000000063172000000065142000000000000000000054231000000043251000000032154000000084365000,
    0x65182000000001207401000043182000000000000000000053241000000000000000000054361000000072143000000064295000000054261000000001205401000000000000000043185000000043187000000053172000000076395000000000000000000000000000000064251000000000000000000032154000000064193000000000000000000053182000000000000000000074153000000054132000000075182000000054192000000000000000000062143000000043291000000083165000000054182000000054176000000086375100000000746501000043271000000065271000000032184000000074152000000053281000000062183000000064182000000075163000000000000000000000000000000000749801000073261000000053281000000000000000000000000000000000000000000043271000000065321000000065231000000042173000000054192000000043291000000083251000000001208701000063152000000053182000000064321000000065187000000053281000000064285000000053291000000063281000000043281000000052143000000053172000000054281000000063251000000000968701000001205401000076598000000065132000000043152000000043281000000064271000000075142000000054231000000086251000000075142000000054132000000054132000000076231000000072143000000000000000000065421000000063172000000063241000000054132000000087496100000042173000000076183000000043152000000063241000000053281000000053281000000042173000000042183000000063251000000063182000000074183000000042186000000032164000000072143000000053281000000043271000000054172000000043152000000054132000000065132000000000426501000073241000000065498000000063251000000054192000000054198000000043261000000073281000000076598000000000000000000065197000000032165000,
    0x63172000000083271000000063241000000076132000000053271000000076132000000000548701000075143000000054192000000065174000000054172000000043251000000001406501000074283100000000968701000064193000000043152000000000000000000063187000000053182000000076541000000064381000000043251000000054192000000054261000000076183000000053182000000032154000000064132000000054162000000074163000000065184000000072143000000052143000000000000000000075143000000052187000000065132000000085342100000032185000000042183000000043165000000082153000000063241000000052163000000004103201000001205401000065184000000062183000000073284100000054162000000043271000000054132000000073261000000076231000000076395000000075396000000043281000000043261000000072153000000004103201000054132000000064183000000053182000000043271000000065182000000063271000000054192000000043152000000054182000000042173000000062173000000000000000000063251000000074182000000064321000000053281000000054187000000065184000000054132000000000000000000083271000000075164000000064132000000054192000000043281000000073182000000032184000000074132000000054271000000032185000000054132000000075184000000063251000000053284100000063251000000063251000000074183000000053241000000076594000000054182000000042173000000074295000000043261000000065182000000054182000000003206401000032176000000000216501000032174000000054132000000032175000000043261000000065341000000004105301000064197000000054321000000053182000000064187000000054132000000084132000000054132000000065132000000074162000000072153000000075283000000053162000000075496000,
    0x87132000000000000000000043261000000065193000000043152000000076498000000043187000000054132000000000000000000074152000000076184000000072143000000063172000000001605401000075364000000072153000000000000000000054321000000072163000000075182000000074382000000043182000000072143000000043281000000005203101000000000000000076132000000003506201000076241000000000000000000042165000000000000000000076185000000072183000000001705401000053241000000000000000000032185000000000000000000054132000000054182000000054192000000032186000000000418701000000548601000054321000000000318701000043182000000053172000000076182000000063241000000063251000000054261000000042187000000076183000000076193000000000000000000043291000000065132000000063172000000043281000000000000000000043182000000054182000000063172000000000000000000043152000000001205401000043251000000084162000000065174000000043261000000065174000000063241000000032184000000043261000000000000000000065231000000074296000000062143000000075243000000053182000000062174000000054261000000062175000000076132000000000000000000074382000000065187000000063142000000062153000000064271000000000000000000063291000000043281000000054361000000054321000000084362100000000000000000005218002000063251000000054321000000065398000000053241000000065184000000065183000000054381000000075132000000073152000000053162000000074398100000097205103000043251000000064271000000054281000000043281000000083274100000053172000000054381000000065187000000073261000000064231000000042173000000000000000000000659801000072183000000043172000000000000000,
    0x4302101000063187000000063182000000063152000000054271000000053162000000054162000000000318701000053172000000000000000000001407601000065182000000002507301000000215401000032187000000072143000000073286100000064132000000064187000000065132000000032154000000043261000000053172000000063241000000000000000000001307401000043271000000074132000000076184000000054187000000043152000000074132000000032175000000000547601000073182000000083152000000000000000000054162000000065193000000053271000000053182000000073251000000000000000000000000000000053172000000054286000000064295000000000000000000000000000000074132000000065481000000062173000000000769801000065182000000043182000000043261000000073261000000053241000000073152000000032154000000054192000000064391000000065182000000043281000000032154000000053182000000053271000000076184000000000000000000072198000000075143000000054321000000053241000000032174000000053264000000054281000000073241000000064193000000063251000000073182000000043291000000004103201000053281000000063241000000065391000000062183000000064132000000075142000000074182000000032154000000053162000000000000000000042185000000076193000000065183000000000000000000063142000000054281000000065241000000032187000000053241000000076241000000054182000000054132000000053241000000074285000000063241000000043281000000043251000000043251000000043271000000065491000000043287000000032165000000043261000000064193000000032198000000043261000000043261000000074281000000000000000000054132000000000418701000064321000000065321000000054381000000054172000000065193000,
    0x65132000000087132000000054172000000043281000000032187000000043265000000043251000000053172000000076184000000042183000000004205101000087153000000043281000000065142000000043261000000072153000000065184000000062143000000054182000000098576400000065241000000000418701000065421000000087132000000062153000000053271000000054182000000065132000000073184000000063152000000083025103000004105301000065271000000072183000000084152000000042173000000065372000000053142000000065498000000064283000000043182000000073198000000062173000000062143000000064283000000072153000000000328101000075163000000065231000000042187000000063154000000042185000000043271000000043182000000053281000000043281000000074132000000043165000000001205401000062143000000065341000000065132000000062187000000064391000000032154000000043251000000042185000000054281000000054281000000002708401000054321000000053261000000063241000000043187000000001406501000053241000000043281000000062153000000084163000000085142000000054172000000063241000000085142000000052187000000087132000000076182000000054261000000032198000000076498000000074152000000002876501000064291000000052143000000043281000000072153000000054192000000002105301000043281000000032165000000032154000000072143000000043261000000062154000000042173000000076521000000054231000000003206401000052143000000072153000000054162000000075183000000065173000000000318501000043187000000062183000000065173000000063281000000043152000000001407601000054132000000054172000000087496100000072153000000032184000000045602103000043182000000063281000000054391000,
    0x64132000000076184000000072183000000073261000000006203101000054172000000053271000000052143000000054172000000043152000000081305203000054132000000043162000000053271000000054261000000043152000000053182000000032187000000042187000000000000000000075164000000053172000000064187000000076143000000053172000000054182000000073198000000054132000000064172000000000958101000053281000000000658701000054132000000004216001000064152000000043281000000032154000000072143000000074251000000074361000000065132000087654321008000054281000000054321000000072153000000054281000000054132000000063187000000084376000000083274000000054132000000054132000000074162000000054162000000074152000000075183000000043251000000052143000000043251000000065193000000054321000000073182000000054321000000043152000000086253000000075132000000002608101000064351000000001406501000074361000000043182000000063295000000062143000000054231000000053187000000054172000000043152000000054132000000003105401000065132000000053172000000053271000000076294000000064173000000072143000000032154000000054132000000065321000000064132000000052143000000076231000000054291000000054371000000074132000000087143000000054321000000043502103000076295000000065174000000065291000000065198000000065187000000063172000000074132000000008412001000054381000000043172000000072183000000065182000000043182000000064182000000063281000000042173000000064187000000065172000000064152000000043251000000064132000000052187000000073142000000063295000000084153000000065182000000032154000000002507401000064132000000043165000000043182000,
    0x43185000000000000000000065498000000076183000000064182000000064295000000074132000000065174000000054321000000074132000000074183000000064182000000064351000000042165000000074132000000000000000000043182000000043261000000065172000000063251000000052173000000065132000000043182000000000000000000065172000000073241000000065193000000054132000000053281000000072153000000007203101000063172000000032184000000062143000000043275000000052143000000072143000000043187000000043281000000073182000000000000000000043281000000001205401000064175000000054192000000000000000000043271000000043251000000065183000000087163000000064132000000063241000000054182000000074152000000043291000000043152000000043291000000043152000000054172000000043291000000043251000000054162000000000000000000053182000000000427601000043271000000063174000000063142000000065172000000065321000000072143000000074132000000053142000000064192000000054381000000072184000000043271000000001307401000082143000000073241000000043152000000043251000000084376000000074132000000043271000000004103201000043251000000043152000000065497000000043182000000054172000000000000000000082165000000054321000000072153000000053281000000076283000000065187000000032154000000054182000000084162000000054132000000063182000000062143000000072143000000073182000000000000000000062184000000043251000000032165000000052173000000000749801000000000000000000000000000074132000000054132000000074132000000000000000000053271000000043261000000042176000000065183000000053271000000052143000000053241000000032184000000076184000000054192000,
    0x62173000000052173000000063182000000054192000000053182000000064321000000076182000000000769801000054321000000043251000000054192000000062183000000053172000000043251000000065321000000065241000000065132000000053162000000074132000000043182000000072143000000000000000000042173000000000328101000064152000000085163000000043271000000042165000000052183000000064182000000065184000000076154000000043271000000053162000000072143000000064173000000074163000000032154000000043291000000074182000000064173000000000000000000043261000000054132000000075283000000074132000000004103201000000649801083715064207000043152000000076132000000062143000000000217601000053271000000032198000000043152000000075183000000083251000000043261000000000968701000052187000000064291000000065183000000054187000000065321000000053182000000052183000000053162000000043152000000054192000000065173000000062173000000043152000000043271000000065231000000054132000000043251000000032184000000064287000000000000000000054391000000053281000000000948101000043281000000053182000000003507201000062143000000002106301000043152000000064182000000053172000000043152000000054321000000074381000000053182000000054381000000083271000000054192000000043251000000002105401000053271000000054192000000054381000000063241000000065421000000064132000000000418701000062183000000042187000000054183000000000318701000054172000000064231000000032165000000064281000000087251000000043281000000054132000000054281000000053162000000043251000000043172000000054132000000000000000000064397000000064321000000053241000000084162000,
    0x54261000000073162000000075164000000054321000000074153000000065174000000000000000000043251000000054321000000053142000000000000000000000769801000043261000000054371000000052143000000065132000000054182000000065198000000000000000000043291000000076153000000054271000000000538101000042165000000063241000000073261000000054321000000072143000000064182000000065182000000054132000000054261000000043152000000043281000000000418701000000000000000074132000000054321000000000000000000001605401000054162000000000000000000064132000000043291000000053172000000054271000000043152000000065392000000064173000000062174000000042165000000032164000000072143000000063281000000001205401000065132000000063187000000053172000000054132000000043251000000065497000000002106301000053142000000043172000000001407601000000319801000043251000000000318701000000000000000032154000000000000000000054392000000000000000000032185000000065142000000000000000000054172000000032185000000043182000000076183000000072163000000083142000000043182000000042173000000043291000000000000000000043182000000042165000000043261000000000000000000075182000000063142000000074182000000054321000000064231000000054132000000054321000000032176000000072185000000072143000000043261000000062143000000064192000000065198000000064295000000074265000000065182000000064387100000043172000000065182000000053172000000053261000000063241000000043281000000054192000000043182000000002106301000042165000000043261000000054391000000054182000000054381000000043172000000052143000000062143000000083241000000054261000000043261000,
    0x2105401000043281000000053172000000043182000000001307501000043182000000000715401000062154000000000000000000084265000000000000000000000000000000000000000000000000000000043152000000065182000000001406501000064132000000000000000000000000000000054321000000043291000000074186000000065183000000064153000000063172000000000000000000000000000000064321000000076498000000052173000000000000000000064391000000054186000000006204102000043281000000064132000000072154000000076231000000000000000000000000000000062143000000064152000000064172000000043152000000043165000000063241000000065421000000053172000000000000000000054182000000065132000000054182000000043172000000000968701000054281000000065487000000043281000000062183000000043172000000074182000000042173000000006328002000054321000000063172000000053274000000001205401000073185000000043281000000062183000000000000000000065231000000043281000000065182000000000000000000082143000000072183000000032174000000054321000000076285000000062143000000000000000000063142000000053264000000054132000000043152000000032154000000052173000000074162000000004103201000064132000000032176000000043281000000054391000000005302101000072154000000084153000000075163000000072153000000062143000000065291000000053182000000065497000000076231000000054281000000001207401000054192000000073241000000043271000000054192000000054261000000054132000000054132000000043261000000074152000000032185000000043172000000062183000000083251000000065281000000043251000000000000000000085176000000001307201000000000000000001205401000032165000000065182000,
    0x54381000000053182000000065498000000062174000000000000000000063198000000054261000000000648701000062153000000065392000000032184000000087132000000076485000000004105301000043281000000000659801000002106301000000000000000065172000000073182000000054182000000074285000000043172000000064132000000054132000000063152000000032186000000043251000000065184000000064321000000043271000000065142000000043152000000064173000000000000000000074162000000000000000000000000000000043291000000000000000000063172000000053172000000054291000000065182000000005312001000065182000000000000000000000000000000032175000000001208701000053172000000075398000000052143000000053261000000032154000000074182000000000000000000063241000000043291000000063271000000073251000000054182000000054271000000000000000000054132000000064193000000054281000000000000000000004706501000086375100000084163000000054321000000032185000000052187000000043261000000000000000000043251000000054381000000062183000000063152000000000000000000054182000000054132000000000000000000000000000000000329801000062174000000043261000000000000000000000000000000082153000000043261000000054132000000000000000000000000000000000000000000000000000000043281000000005203101000054162000000064187000000054271000000043172000000000000000000073251000000043281000000073162000000032154000000043182000000000000000000073251000000043152000000032165000000053186000000075182000000000000000000043182000000062143000000000000000000087132000000043261000000084362100000043271000000000000000000062187000000062143000000065187000000062173000,
    0x418701000065182000000053172000000065187000000052143000000062187000000000318501000000918701000053241000000073241000000098576100000074132000000054261000000043271000000063182000000064153000000043261000000054386000000064281000000003507201000005203101000053142000000032154000000052187000000054321000000032185000000052143000000053261000000053271000000043291000000065132000000054371000000054321000000062143000000001605401000054182000000054182000000063197000000072143000000032154000000064321000000065174000000062143000000043182000000032187000000052187000000043152000000043281000000032165000000053281000000053187000000000658701000002306101000084275000000052143000000084153000000054172000000075132000000076231000000087163000000043261000000062143000000000328101000064132000000063281000000054281000000043251000000065132000000032165000000084275100000052143000000063251000000065183000000082143000000065187000000064187000000076132000000063172000000053172000000065198000000076184000000043276000000064381000000032184000000063172000000000000000000043182000000000000000000074152000000064182000000054132000000065174000000065182000000053172000000074162000000064152000000065132000000065231000000052163000000043291000000064283000000075183000000054381000000002507401000063152000000062143000000062143000000053182000000000000000000087253000000054291000000000000000000065421000000032165000000053281000000000769801000043182000000063271000000064398000000076243000000075382000000073182000000043271000000063198000000032175000000000000000000053187000000032165000,
    0x65231000000043281000000065182000000072143000000000319801000054172000000065132000000063241000000000000000000000000000000052187000000000000000000008321001000042173000000054291000000060315203000002306501000043261000000054321000000073198000000076251000000063275100000064152000000053241000000042187000000043182000000000000000000052173000000054172000000000000000000043182000000063185000000054176000000000659801000064321000000053172000000043261000000043251000000032154000000063241000000032154000000054192000000072143000000032165000000063142000000054182000000054261000000053186000000043152000000008213001000063198000000063152000000043281000000006203101000053142000000065182000000075486000000043271000000065321000000063152000000074132000000054231000000054162000000065274100000043152000000052173000000076251000000053271000000054192000000063142000000043251000000054132000000054172000000000000000000000215401000032154000000052143000000054321000000000218701000054176000000032154000000053281000000065241000000054132000000064153000000054132000000073241000000043281000000074132000000063172000000000000000000032154000000043281000000072143000000073162000000086152000000005302101000052143000000064291000000000418701000054321000000043261000000054132000000005203101000043271000000004103201000043251000000043281000000074286000000032184000000063295000000043152000000043152000000043281000000063281000000043271000000003857601000054172000000054261000000000216501000074261000000032165000000076431000000063251000000032198000000076241000000064283000000043291000,
    0x43165000000043281000000000000000000082143000000065182000000082154000000043281000000076284000000065174000000054162000000043291000000076498000000065274000000052143000000032154000000054172000000043152000000076284000000043182000000053264000000065193000000063241000000063142000000053284000000032184000000062173000000053291000000064172000000073152000000043152000000043271000000053187000000043165000000043281000000043281000000082154000000000000000000054281000000064132000000006302101000065491000000000000000000000000000000087154000000052187000000000000000000000000000000000418701000001205401000062143000000063281000000054132000000000000000000043251000000082154000000043152000000043185000000043152000000065132000000064391000000054271000000000000000000087564300000000958101000000000000000076251000000043182000000043251000000054182000000065182000000043271000000053186000000065231000000043251000000074132000000064182000000054321000000043172000000053182000000032175000000087153000000000000000000072185000000053281000000000000000000000000000000054182000000043291000000064152000000054192000000052173000000043172000000043251000000043281000000000000000000000000000000043172000000054132000000001307601000052143000000043165000000042153000000043281000000052143000000042173000000083142000000054192000000043261000000043152000000063182000000054132000000076382000000053182000000072143000000063281000000064187000000054132000000042173000000076143000000062183000000043187000000054271000000043271000000054182000000073182000000002105401000064281000000072153000,
    0x42173000000074382100000054321000000053172000000063241000000000715401000065132000000043172000000054271000000000000000000065193000000073281000000000000000000043152000000032176000000062187000000064321000000054271000000032154000000000000000000043251000000000000000000032185000000000317501000062173000000000000000000000000000000073182000000043271000000000000000000062183000000000000000000042187000000082154000000053172000000000000000000043175000000000000000000000000000000000000000000062143000000043152000000054281000000054182000000001847601000053271000000076153000000000000000000054182000000032165000000042173000000000000000000043251000000043251000000000000000000063251000000065182000000000000000000000428101000054321000000053162000000000000000000065281000000054231000000086143000000001205401000043261000000052173000000065184000000053261000000065291000000074182000000065132000000043152000000008412001000074183000000054132000000072143000000076193000000065132000000043261000000054192000000054381000000073251000000054132000000054132000000064382000000074162000000054192000000053281000000054281000000064132000000043291000000063142000000043185000000054281000000000000000000000000000000065173000000000000000000063152000000065132000000000000000000084132000000043152000000074132000000006302101000000000000000065183000000053182000000062173000000074152000000054172000000000000000000000000000000000000000000043152000000065182000000001307501000053182000000054391000000032165000000052163000000065498000000043281000000043152000000043281000000075396000,
    0x54391000000065182000000032154000000052173000000053182000000064321000000042187000000000328101000054172000000064187000000000000000000043186000000000000000000000000000000043182000000043271000000075183000087654231006000062183000000032187000000053291000000074162000000042185000000065421000000054381000000076143000000064153000000032165000000072183000000072143000000087243000000084396100000000000000000063291000000065183000000043182000000062173000000043291000000043261000000043291000000086172000000062187000000062173000000073165000000072143000000084153000000082143000000064173000000083614003000007213001000063241000000063182000000032185000000053187000000001406501000075264000000087465300000072143000000063187000000032187000000086275100000032187000000043287000000075142000000054271000000074182000000063182000000076143000000000000000000074183000000005203101000004105301000002306501000000000000000043152000000086143000000042173000000043261000000000000000000073152000000076152000000063142000000001307501000054132000000054182000000000846501000073165000000000000000000000000000000065132000000032154000000054182000000065491000000073286000000053281000000043172000000043182000000043291000000043281000000073261000000000000000000064173000000074183000000004218002000076398000000043251000000064231000000007315002000063142000000004105301000000000000000062143000000063281000000074162000000087132000000054321000000053172000000072153000000000000000000062143000000043152000000000000000000053172000000054192000000000000000000065132000000054132000000063241000,
    0x7328400000006214300000007614300000004327100000005438100000007514300000007418200000004329100000005218300000003217600000006518200000004319700000000000000000006218700000000000000000005316200000006317200000006418200000004219800000006428100000005328100000007214300000005416200000006518200000005429100000006513200000006518200000004326100000004326100000004315200000005428100000006428100000008315200000005419200000005426100000005217300000006518200000005418600000005437100000005427100000000000000000000021650100006513200000004325100000000120650100004327100000006528100000006324100000000410320100005326100000000000000000005316200000007518400000000000000000000210630100006217300000004318200000008765100000007413200000007324100000005432100000004325100000006315200000000120430100006418300000004328100000000000000000006528100000005413200000005416200000006518300000000000000000003218700000004329100000008325400000000000000000006513200008765432100c000043261000000001406501000087132000000000000000000064192000000032154000000072183000000074132000000076184000000065132000000043251000000000000000000043152000000054321000000001307501000076132000000053182000000000000000000063182000000076385000000042183000000053182000000064321000000053162000000043261000000073261000000052143000000063198000000065231000000054281000000074182000000032184000000054281000000006302101000074281000000064152000000005103201000082154000000000000000000065271000000076295000000053182000000083241000000062143000000065143000000042187000000054321000000032184000000000000000000054132000,
    0x72154000000042173000000005103201000065231000000076231000000065182000000084275000000043152000000042173000000074152000000076241000000043281000000054162000000064132000000065184000000076598000000063152000000032154000000043152000000064173000000032198000000043187000000000649801000076184000000064187000000043261000000054321000000064187000000072143000000063281000000053271000000054321000000000216501000084376000000087395100000043251000000043152000000064231000000053187000000064251000000065182000000072183000000000000000000054371000000043187000000043281000000043182000000043251000000043271000000054132000000064291000000065321000000084162000000003106401000054182000000000000000000003206101000065198000000053172000000032154000000043152000000001406501000074183000000062143000000053182000000053241000000086274100000065132000000053172000000074132000000065187000000000000000000043172000000074132000000065187000000054132000000000316501000072184000000053281000000084165000000032165000000043182000000053172000000076283000000032185000000032154000000064271000000062143000000084392100000074132000000043261000000053271000000042187000000084165000000065182000000043251000000032165000000063182000000083274100000001648701000043281000000072143000000032154000000065132000000043182000000052163000000064283000000087241000000052143000000054321000000062173000000043182000000054182000000054182000000043251000000064281000000065421000000043261000000053182000000053281000000043251000000052143000000074162000000000000000000043152000000054132000000073182000000000000000,
    0x54132000000043152000000053142000000075142000000054381000000043182000000053176000000065182000000053162000000074281000000043261000000032176000000043261000000053172000000043271000000065381000000063241000000065187000000043261000000052183000000005203101000043271000000063254000000072143000000054321000000002106301000074153000000032165000000043271000000076193000000052173000000062143000000072163000000004105301000064321000000054261000000053162000000084165000000063271000000054321000000054172000000043261000000074132000000043281000000053284000000042173000000043281000000054172000000064152000000062183000000064382000000032154000000063251000000043165000000000219801000053271000000000968701000043182000000063251000000000428701000063251000000073241000000053142000000052143000000054281000000054192000000053264000000054371000000043281000000064275000000032185000000084275000000032174000000065283000000043172000000042186000000043291000000062143000000063291000000032154000000043281000000001207401000043261000000032165000000076193000000062143000000054391000000043251000000053182000000065231000000065183000000063142000000043165000000076395000000000736501000054176000000052143000000063271000000043251000000065142000000052143000000073241000000043291000000001205401000065182000000072154000000084132000000065174000000043291000000065132000000065184000000054172000000043182000000063251000000006203101000052143000000043175000000042173000000065281000000053281000000065321000000032154000000064132000000000958101000054381000000065241000000043291000000075183000,
    0x53281000000053162000000062183000000000000000000072143000000064395000000063152000000043291000000064182000000074132000000043165000000003206401000043162000000054132000000075396000000062143000000000000000000062143000000065183000000052187000000001207501000000000000000043182000000087163000000000000000000065182000000076182000000064281000000096587400000064152000000065421000000054192000000043285000000053281000000043251000000073241000000065431000000032154000000064183000000064382000000053142000000053172000000064391000000053198000000073251000000074162000000072153000000063241000000043251000000043261000000054162000000052173000000073261000000032174000000063172000000064291000000000428101000043281000000074132000000053172000000043152000000076598000000065198000000043162000000065231000000000948101000043251000000063281000000083275100000064381000000043152000000043261000000063152000000053172000000054321000000001407501000043152000000064153000000054291000000032165000000064351000000043281000000054386000000075143000000054132000000052143000000054321000000053182000000000328701000000428601000000216501000072163000000072184000000076293000000054162000000065231000000053182000000042153000000032165000000054281000000054172000000001407501000054321000000065391000000052173000000053182000000073241000000054281000000065173000000076193000000075362000000054281000000054162000000083162000000084163000000001407501000075184000000043291000000006214002000074152000000043251000000062183000000043182000000065132000000054182000000000328101000063152000,
    0x83142000000074153000000000000000087635142008000076251000000054132000000062187000000062183000000053271000000042153000000062183000000054321000000053281000000043271000000054231000000000000000000054192000000064187000000076132000000054182000000074152000000003206401000000000000000043261000000072143000000074152000000054132000000000000000000000000000000000000000000053241000000054162000000073251000000053264000000074132000000054381000000000000000000063172000000064381000000075182000000000000000000000537601000062183000000043281000000000000000000076198000000063198000000063142000000053172000000054281000000000000000000087163000000042187000000054182000000063241000000000000000000076598000000000000000000065498000000052173000000054321000000053172000000032185000000000000000000074132000000000000000000065281000000042185000000043281000000073281000000000000000000064132000000052143000000000000000000065193000000063251000000063172000000043291000000073152000000053162000000053281000000065182000000054271000000000000000000054321000000043172000000053281000000054132000000075184000000062143000000054132000000064187000000083172000000063281000000032185000000065291000000053172000000065182000000001426001]

def pickWitness (g : ℕ) : ℕ :=
  let b := g % 1943
  let t := (offsets[b / 128]?.getD 0 >>> (16*(b % 128))) % 65536
  let u := (g % 8163 + t) % 8163
  (embeddings[u / 128]?.getD 0 >>> (48*(u % 128))) % 281474976710656

def leaf (n g : ℕ) := blocks suite n g (pickWitness g)

end Ten

namespace Ten

theorem suite_ok : ∀ p ∈ suite, Blocked p := by
  intro p hp
  simp only [suite, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact patK33_blocked
  · exact patTetra_blocked
  · exact blockedPatTri
  · exact blockedPatMiss
  · exact blockedPat8x5
  · exact blockedPat9x52
  · exact blockedPat9x73
  · exact blockedPat9x85
  · exact blockedPat9x88
  · exact blockedPat9x126
  · exact blockedPat9x130
  · exact blockedPat9x153
  · exact blockedPat9x175
  · exact blockedPat10x10
  · exact blockedPat10x12

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass5x10 : degreeCheck leaf 5 10 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass6x13 : degreeCheck leaf 6 13 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass7x16 : degreeCheck leaf 7 16 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass8x19 : degreeCheck leaf 8 19 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass8x20 : degreeCheck leaf 8 20 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s0 : sliceCheck leaf 9 22 8 0 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s1 : sliceCheck leaf 9 22 8 1 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s2 : sliceCheck leaf 9 22 8 2 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s3 : sliceCheck leaf 9 22 8 3 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s4 : sliceCheck leaf 9 22 8 4 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s5 : sliceCheck leaf 9 22 8 5 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s6 : sliceCheck leaf 9 22 8 6 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x22s7 : sliceCheck leaf 9 22 8 7 = true := by decide +kernel

private theorem pass9x22 : degreeCheck leaf 9 22 = true := by
  apply allSlices (buckets := 8) (by decide)
  intro idx hi
  interval_cases idx
  · exact pass9x22s0
  · exact pass9x22s1
  · exact pass9x22s2
  · exact pass9x22s3
  · exact pass9x22s4
  · exact pass9x22s5
  · exact pass9x22s6
  · exact pass9x22s7

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass9x23 : degreeCheck leaf 9 23 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass10x26s0 : sliceCheck leaf 10 26 2 0 = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
private theorem pass10x26s1 : sliceCheck leaf 10 26 2 1 = true := by decide +kernel

private theorem pass10x26 : degreeCheck leaf 10 26 = true := by
  apply allSlices (buckets := 2) (by decide)
  intro idx hi
  interval_cases idx
  · exact pass10x26s0
  · exact pass10x26s1


theorem allCounts
    (pass5x10 : degreeCheck leaf 5 10 = true)
    (pass6x13 : degreeCheck leaf 6 13 = true)
    (pass7x16 : degreeCheck leaf 7 16 = true)
    (pass8x19 : degreeCheck leaf 8 19 = true)
    (pass8x20 : degreeCheck leaf 8 20 = true)
    (pass9x22 : degreeCheck leaf 9 22 = true)
    (pass9x23 : degreeCheck leaf 9 23 = true)
    (pass10x26 : degreeCheck leaf 10 26 = true)
    (n e : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 10)
    (he : (if n=10 then 26 else 3*n-5) ≤ e)
    (he' : n*(e-(3*n-9)) ≤ 2*e) : degreeCheck leaf n e = true := by
  have h : (n = 5 ∧ e = 10) ∨
      (n = 6 ∧ e = 13) ∨
      (n = 7 ∧ e = 16) ∨
      (n = 8 ∧ e = 19) ∨
      (n = 8 ∧ e = 20) ∨
      (n = 9 ∧ e = 22) ∨
      (n = 9 ∧ e = 23) ∨
      (n = 10 ∧ e = 26) := by
    interval_cases n <;> norm_num at he he' ⊢ <;> omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pass5x10
  · exact pass6x13
  · exact pass7x16
  · exact pass8x19
  · exact pass8x20
  · exact pass9x22
  · exact pass9x23
  · exact pass10x26

theorem packBound (hc : ∀ n e : ℕ, 5 ≤ n → n ≤ 10 → (if n=10 then 26 else 3*n-5) ≤ e →
    n*(e-(3*n-9)) ≤ 2*e → degreeCheck leaf n e = true) :
    type_of% @OMA.S_ten_equal_spheres_at_most_25_contacts.main := by
  by_contra bad
  obtain ⟨n,e,G,x,h,hx⟩ := canon bad
  obtain ⟨m,hm,hG⟩ := covered h leaf hc
  exact blocks_sound suite_ok hx hG hm

end Ten

theorem OMA.solution : type_of% @OMA.S_ten_equal_spheres_at_most_25_contacts.main := by
  exact Ten.packBound (Ten.allCounts Ten.pass5x10 Ten.pass6x13 Ten.pass7x16 Ten.pass8x19 Ten.pass8x20 Ten.pass9x22 Ten.pass9x23 Ten.pass10x26)
