import OMAStatements.S_mo_69397

/-!
# A dihedral group that cannot occur as the rational points of a connected unipotent group

We use the first nonzero matrix entry in order of increasing distance from
the diagonal. Passing to the identity component of its kernel gives a
central quotient with two rational points. Four such steps suffice for
the group of order sixteen. A change of the third subgroup, if needed,
makes it centralize the second. The reflection then forces the second
subgroup to have exponent two, although it contains the square of the
rotation of order eight.
-/

/- A group obstruction for a flag with four successive quotients -/

open scoped commutatorElement

namespace DihedralObstruction

variable {G : Type*} [Group G]

/-- The three successive subgroups have dimensions one, two and three.
The hypotheses isolate the geometric inputs to the group argument. -/
structure Flag (G : Type*) [Group G] where
  C : Subgroup G
  N : Subgroup G
  K : Subgroup G
  cn : C ≤ N
  nk : N ≤ K
  central : ∀ x ∈ C, ∀ g : G, Commute g x
  kn : ∀ k ∈ K, ∀ n ∈ N, Commute k n
  stepN : ∀ g : G, ∀ n ∈ N, ⁅g,n⁆ ∈ C
  stepK : ∀ g : G, ∀ k ∈ K, ⁅g,k⁆ ∈ N
  stepG : ∀ g h : G, ⁅g,h⁆ ∈ K
  squareG : ∀ g : G, g * g ∈ K
  squareK : ∀ k ∈ K, k * k ∈ N
  invC : ∀ c ∈ C, c⁻¹ = c
  squareN : ∀ n ∈ N, n * n ∈ C
  /-- A connected family of elements of order dividing two in N through
  the identity lies in C. Only the following family is needed. -/
  norm : ∀ s : G, s * s = 1 → (∀ n ∈ N, s * n * s⁻¹ = n⁻¹) →
    (∀ k ∈ K, s * k * s⁻¹ * k ∈ N ∧
      (s * k * s⁻¹ * k) * (s * k * s⁻¹ * k) = 1) →
    ∀ k ∈ K, s * k * s⁻¹ * k ∈ C
  /-- A connected family of central elements of K lies in N if K is nonabelian. -/
  centers : ∀ s : G, (∀ g : G, ∀ k ∈ K, Commute ⁅s,g⁆ k) →
    (∀ g : G, ⁅s,g⁆ ∈ N) ∨ (∀ x ∈ K, ∀ y ∈ K, Commute x y)
  /-- The image of squaring in K modulo N is either trivial or surjective. -/
  squares : ∀ s : G, (∀ g : G, ⁅s,g*g⁆ ∈ C) → (∃ k ∈ K, ⁅s,k⁆ ∉ C) →
    ∀ g : G, g * g ∈ N
  /-- Nonconstant commutator images cover N modulo C. -/
  coverN : ∀ g : G, (∃ k ∈ K, ⁅g,k⁆ ∉ C) →
    ∀ n ∈ N, ∃ k ∈ K, ∃ c ∈ C, n = ⁅g,k⁆ * c
  /-- If every element either centralizes K modulo C or inverts N,
  the same alternative holds on the whole group. -/
  irreducible : (∀ g : G, (∀ k ∈ K, ⁅g,k⁆ ∈ C) ∨ (∀ n ∈ N, g * n * g⁻¹ = n⁻¹)) →
    (∀ g : G, ∀ k ∈ K, ⁅g,k⁆ ∈ C) ∨ (∀ g : G, ∀ n ∈ N, g * n * g⁻¹ = n⁻¹)

namespace Flag

variable (F : Flag G)

theorem invertComm {g k : G} (h : Commute (g * g) k) :
    g * ⁅g,k⁆ * g⁻¹ = ⁅g,k⁆⁻¹ := by
  rw [commutatorElement_def]
  calc
    _ = (g * g * k) * g⁻¹ * k⁻¹ * g⁻¹ := by group
    _ = _ := by rw [h.eq]; group

theorem invert {g : G} (h : ∀ k ∈ F.K, Commute (g * g) k)
    (hn : ∃ k ∈ F.K, ⁅g,k⁆ ∉ F.C) :
    ∀ n ∈ F.N, g * n * g⁻¹ = n⁻¹ := by
  intro n nN
  obtain ⟨k, kK, c, cC, rfl⟩ := F.coverN g hn n nN
  have hc : g * c * g⁻¹ = c := by rw [(F.central c cC g).eq]; group
  have hi := F.invC c cC
  rw [show g * (⁅g,k⁆ * c) * g⁻¹ = (g * ⁅g,k⁆ * g⁻¹) * (g * c * g⁻¹) by group,
    invertComm (h k kK), hc, mul_inv_rev, hi, (F.central c cC _).eq]


theorem normCentral {s : G} (hs : s * s = 1)
    (hi : ∀ n ∈ F.N, s * n * s⁻¹ = n⁻¹) :
    ∀ k ∈ F.K, s * k * s⁻¹ * k ∈ F.C := by
  apply F.norm s hs hi
  intro k hk
  have hn : s * k * s⁻¹ * k ∈ F.N := by
    rw [show s * k * s⁻¹ * k = ⁅s,k⁆ * (k*k) by rw [commutatorElement_def]; group]
    exact F.N.mul_mem (F.stepK s k hk) (F.squareK k hk)
  refine ⟨hn, ?_⟩
  calc
    _ = s * k * s⁻¹ * (k * (s * k * s⁻¹ * k)) := by group
    _ = s * k * s⁻¹ * (s * k * s⁻¹ * k * k) := by rw [(F.kn k hk _ hn).eq]
    _ = s * (k * k) * s⁻¹ * (k * k) := by group
    _ = 1 := by rw [hi _ (F.squareK k hk), inv_mul_cancel]

theorem conjugateK (g : G) {k : G} (hk : k ∈ F.K) : g * k * g⁻¹ ∈ F.K := by
  rw [show g * k * g⁻¹ = ⁅g,k⁆ * k by rw [commutatorElement_def]; group]
  exact F.K.mul_mem (F.stepG g k) hk

theorem action {s : G} (hi : ∀ n ∈ F.N, s * n * s⁻¹ = n⁻¹)
    (hn : ∀ k ∈ F.K, s * k * s⁻¹ * k ∈ F.C)
    (g : G) {k : G} (hk : k ∈ F.K) :
    s * (g * k * g⁻¹) * s⁻¹ = g * (s * k * s⁻¹) * g⁻¹ := by
  have hc := F.central _ (hn k hk) g
  have he : g * (s * k * s⁻¹ * k) * g⁻¹ = s * k * s⁻¹ * k := by rw [hc.eq]; group
  have hd := F.central _ (hn k hk) ⁅g,k⁆⁻¹
  calc
    _ = (s * ⁅g,k⁆ * s⁻¹) * (s * k * s⁻¹ * k) * k⁻¹ := by
      rw [commutatorElement_def]; group
    _ = (s * k * s⁻¹ * k) * ⁅g,k⁆⁻¹ * k⁻¹ := by rw [hi _ (F.stepK g k hk), hd.eq]
    _ = (s * k * s⁻¹ * k) * k⁻¹ * ⁅g,k⁆⁻¹ := by
      rw [mul_assoc, ← ((F.kn _ hk _ (F.stepK g k hk)).inv_left.inv_right).eq, ← mul_assoc]
    _ = _ := by rw [← he, commutatorElement_def]; group

theorem centralizes {s : G} (hi : ∀ n ∈ F.N, s * n * s⁻¹ = n⁻¹)
    (hn : ∀ k ∈ F.K, s * k * s⁻¹ * k ∈ F.C)
    (g : G) (k : G) (hk : k ∈ F.K) : Commute ⁅s,g⁆ k := by
  have h := F.action hi hn g (F.conjugateK s⁻¹ (F.conjugateK g⁻¹ hk))
  change ⁅s,g⁆ * k = k * ⁅s,g⁆
  rw [commutatorElement_def]
  calc
    _ = s * (g * (s⁻¹ * (g⁻¹ * k * g⁻¹⁻¹) * s⁻¹⁻¹) * g⁻¹) * s⁻¹ *
        (s * g * s⁻¹ * g⁻¹) := by group
    _ = _ := by rw [h]; group

theorem squareCentralizes {s : G} (hs : s * s = 1) (h : ∃ k ∈ F.K, ⁅s,k⁆ ∉ F.C) :
    ∀ g : G, ∀ k ∈ F.K, Commute (g * g) k := by
  have hi := F.invert (g := s) (by intros; rw [hs]; exact Commute.one_left _) h
  have hn := F.normCentral hs hi
  rcases F.centers s (F.centralizes hi hn) with hN | hK
  · have hC : ∀ g : G, ⁅s,g*g⁆ ∈ F.C := by
      intro g
      have he : ⁅s,g*g⁆ = (⁅s,g⁆ * ⁅s,g⁆) * ⁅g,⁅s,g⁆⁆ := by
        rw [commutatorElement_mul_right_eq_mul_conj]
        have hc := F.central _ (F.stepN g _ (hN g)) ⁅s,g⁆
        calc
          _ = ⁅s,g⁆ * (⁅g,⁅s,g⁆⁆ * ⁅s,g⁆) := by
            simp only [commutatorElement_def]; group
          _ = _ := by rw [← hc.eq, mul_assoc]
      rw [he]
      exact F.C.mul_mem (F.squareN _ (hN g)) (F.stepN g _ (hN g))
    exact fun g k hk => (F.kn k hk _ (F.squares s hC h g)).symm
  · exact fun g => hK _ (F.squareG g)

/-- The presence of a reflection acting nontrivially from K to N/C forces
N to have exponent two. -/
theorem obstruction {s : G} (hs : s * s = 1) (h : ∃ k ∈ F.K, ⁅s,k⁆ ∉ F.C) :
    ∀ n ∈ F.N, n⁻¹ = n := by
  have hsq := F.squareCentralizes hs h
  have hd : ∀ g : G, (∀ k ∈ F.K, ⁅g,k⁆ ∈ F.C) ∨ (∀ n ∈ F.N, g * n * g⁻¹ = n⁻¹) := by
    intro g
    by_cases he : ∃ k ∈ F.K, ⁅g,k⁆ ∉ F.C
    · exact Or.inr (F.invert (hsq g) he)
    · exact Or.inl fun k hk => Classical.byContradiction fun hn => he ⟨k,hk,hn⟩
  rcases F.irreducible hd with h₁ | h₂
  · obtain ⟨k,hk,hkc⟩ := h
    exact (hkc (h₁ s k hk)).elim
  · intro n hn
    simpa using (h₂ 1 n hn).symm

end Flag
end DihedralObstruction

/- The rotation of order eight -/

open scoped commutatorElement
open DihedralGroup OMA.S_mo_69397

namespace DihedralObstruction

theorem noRotation {H : Type*} [Group H] (F : Flag H)
    (e : DihedralGroup 8 →* H) (he : Function.Injective e)
    (hr : e (r 1) ∈ F.K) : False := by
  have hs : e (sr 0) * e (sr 0) = 1 := by rw [← map_mul, sr_mul_self, map_one]
  have hn : ⁅e (sr 0), e (r 1)⁆⁻¹ ≠ ⁅e (sr 0), e (r 1)⁆ := by
    rw [← map_commutatorElement, ← map_inv]
    exact fun h => (by decide : (⁅sr 0, r 1⁆ : DihedralGroup 8)⁻¹ ≠ ⁅sr 0, r 1⁆) (he h)
  have hc : ⁅e (sr 0), e (r 1)⁆ ∉ F.C := fun h => hn (F.invC _ h)
  exact hn (F.obstruction hs ⟨_, hr, hc⟩ _ (F.stepK _ _ hr))

noncomputable abbrev extend (n : ℕ) :=
  Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))

theorem extendInjective (n : ℕ) : Function.Injective (extend n) := by
  intro x y h
  apply Units.ext
  exact Matrix.map_injective (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective
    (congrArg Units.val h)

/-- The flag needed for the dihedral obstruction. -/
def GeometricStep : Prop :=
  ∀ (n : ℕ) (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure (ZMod 2)))),
    IsConnectedUnipotent U →
    ∀ e : DihedralGroup 8 ≃* U.comap (extend n),
      ∃ F : Flag U, (extend n).subgroupComap U (e (r 1)) ∈ F.K

end DihedralObstruction

/- Matrix topology, polynomial words and rational points -/

open TopologicalSpace MvPolynomial OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

noncomputable section

abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Pol (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n × Fin n) K

variable {K : Type} [Field K] {n : ℕ}

def entries (A : Mat K n) (i : Fin n × Fin n) : K := A i.1 i.2

def point (A : Mat K n) : PrimeSpectrum (Pol K n) := pointToPoint (entries A)

theorem point_preimage (S : Set (Pol K n)) :
    point ⁻¹' PrimeSpectrum.zeroLocus S = matrixZeros S := by
  ext A
  change (S ⊆ (vanishingIdeal K {entries A} : Ideal (Pol K n))) ↔ _
  exact ⟨fun h p hp => (mem_vanishingIdeal_singleton_iff _ _).mp (h hp),
    fun h p hp => (mem_vanishingIdeal_singleton_iff _ _).mpr (h p hp)⟩

section
local instance matTop : TopologicalSpace (Mat K n) := zariskiMatrix K n

theorem closed_zeros (S : Set (Pol K n)) : IsClosed (matrixZeros S : Set (Mat K n)) :=
  isOpen_compl_iff.mp (GenerateOpen.basic _ ⟨S, rfl⟩)

theorem inducing_point : Topology.IsInducing (point (K := K) (n := n)) := by
  constructor
  apply le_antisymm
  · apply continuous_iff_le_induced.mp
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hZ
    rw [point_preimage]
    exact closed_zeros S
  · apply le_generateFrom_iff_subset_isOpen.mpr
    rintro _ ⟨S, rfl⟩
    exact ⟨_, (PrimeSpectrum.isClosed_zeroLocus S).isOpen_compl,
      by rw [Set.preimage_compl, point_preimage]⟩

theorem mat_noetherian : NoetherianSpace (Mat K n) :=
  inducing_point.noetherianSpace

theorem mat_closed_iff {Z : Set (Mat K n)} :
    IsClosed Z ↔ ∃ S : Set (Pol K n), Z = matrixZeros S := by
  refine ⟨fun h => ?_, by rintro ⟨S, rfl⟩; exact closed_zeros S⟩
  obtain ⟨s, hs, rfl⟩ := inducing_point.isClosed_iff.mp h
  obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hs
  exact ⟨S, point_preimage S⟩

def evaluate (A : Mat K n) := (aeval (R := K) (entries A)).mapMatrix (m := Fin n)

theorem continuous_eval (P : Mat (Pol K n) n) :
    Continuous fun A : Mat K n => evaluate A P := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨S, rfl⟩
  rw [Set.preimage_compl]
  have h : (fun A : Mat K n => evaluate A P) ⁻¹' matrixZeros S =
      matrixZeros (bind₁ (entries P) '' S) := by
    ext A
    change (∀ p ∈ S, aeval (entries (evaluate A P)) p = 0) ↔
      ∀ p ∈ bind₁ (entries P) '' S, aeval (entries A) p = 0
    simp only [Set.forall_mem_image, aeval_bind₁]
    rfl
  rw [h]
  exact (closed_zeros _).isOpen_compl

theorem closed_point (A : Mat K n) : IsClosed ({A} : Set (Mat K n)) := by
  let S : Set (Pol K n) := Set.range (fun i => X i - C (entries A i))
  apply mat_closed_iff.mpr
  refine ⟨S, ?_⟩
  ext B
  change B = A ↔ ∀ p ∈ S, aeval (entries B) p = 0
  simp only [S, Set.forall_mem_range, map_sub, aeval_X, aeval_C, sub_eq_zero]
  exact ⟨by rintro rfl; exact fun _ => rfl, fun h => Matrix.ext fun i j => h (i,j)⟩

end

inductive Word {G : Type} [Group G] : (G → G) → Prop where
  | var : Word id
  | const (g : G) : Word fun _ => g
  | mul {f g : G → G} : Word f → Word g → Word fun x => f x * g x
  | inv {f : G → G} : Word f → Word fun x => (f x)⁻¹

theorem Word.comm {G : Type} [Group G] {f g : G → G} (hf : Word f) (hg : Word g) :
    Word fun x => ⁅f x,g x⁆ := ((hf.mul hg).mul hf.inv).mul hg.inv

abbrev Base := AlgebraicClosure (ZMod 2)
abbrev Ambient (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) Base

variable {U : Subgroup (Ambient n)}

def mat (x : U) : Mat Base n := x.val.val

theorem mat_inj : Function.Injective (mat (U := U)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

abbrev groupTop (U : Subgroup (Ambient n)) : TopologicalSpace U :=
  induced mat (zariskiMatrix Base n)

section
local instance gTop : TopologicalSpace U := groupTop U
local instance mTop : TopologicalSpace (Mat Base n) := zariskiMatrix Base n

theorem inducing_mat : Topology.IsInducing (mat (U := U)) := ⟨rfl⟩

theorem group_noetherian : NoetherianSpace U := by
  have : NoetherianSpace (Mat Base n) := mat_noetherian
  exact inducing_mat.noetherianSpace

theorem group_t1 : T1Space U := by
  constructor
  intro x
  rw [← Set.preimage_image_eq {x} mat_inj, Set.image_singleton]
  exact (closed_point _).preimage inducing_mat.continuous

theorem range_mat : Set.range (mat (U := U)) =
    (fun g : Ambient n => g.val) '' (U : Set _) := by
  ext A
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, e⟩ => ⟨⟨x,hx⟩, e⟩⟩

theorem group_connected (h : IsConnectedUnipotent U) : IsPreconnected (Set.univ : Set U) := by
  rw [← inducing_mat.isPreconnected_image, Set.image_univ, range_mat]
  exact h.2.2.2

theorem unitriangular (h : IsConnectedUnipotent U) (x : U) :
    (∀ i, mat x i i = 1) ∧ ∀ i j, j < i → mat x i j = 0 :=
  h.1 _ ⟨x, x.property, rfl⟩

theorem mat_inv (h : IsConnectedUnipotent U) (x : U) : mat x⁻¹ = (mat x).adjugate := by
  obtain ⟨hd, ht⟩ := unitriangular h x
  have hdet : (mat x).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => ht i j hij)]
    simp [hd]
  calc
    _ = mat x⁻¹ * (mat x * (mat x).adjugate) := by
      rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
    _ = _ := by
      rw [← mul_assoc, show mat x⁻¹ * mat x = 1 from x.val.inv_val, one_mul]

theorem word_polynomial (h : IsConnectedUnipotent U) {f : U → U} (w : Word f) :
    ∃ P : Mat (Pol Base n) n, ∀ x : U, evaluate (mat x) P = mat (f x) := by
  induction w with
  | var => exact ⟨Matrix.mvPolynomialX _ _ _, fun x => Matrix.mvPolynomialX_mapMatrix_aeval _ _⟩
  | const g =>
    refine ⟨(mat g).map C, fun x => Matrix.ext fun i j => ?_⟩
    exact aeval_C _ _
  | mul _ _ ih ik =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ik
    exact ⟨P * Q, fun x => by rw [map_mul, hP, hQ]; rfl⟩
  | inv _ ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P.adjugate, fun x => ?_⟩
    rw [mat_inv h, ← hP]
    exact AlgHom.map_adjugate _ _

theorem group_words (h : IsConnectedUnipotent U) {f : U → U} (w : Word f) : Continuous f := by
  obtain ⟨P, hP⟩ := word_polynomial h w
  apply inducing_mat.continuous_iff.mpr
  exact ((continuous_eval P).comp inducing_mat.continuous).congr (fun x => hP x)

abbrev inc := algebraMap (ZMod 2) Base

theorem closed_range_mat (h : IsConnectedUnipotent U) :
    IsClosed (Set.range (mat (U := U))) := by
  obtain ⟨S, hS⟩ := h.2.1
  rw [range_mat, hS]
  apply mat_closed_iff.mpr
  refine ⟨MvPolynomial.map inc '' S, ?_⟩
  ext A
  change (∀ p ∈ S, eval₂ inc (entries A) p = 0) ↔
    ∀ p ∈ MvPolynomial.map inc '' S, eval₂ (algebraMap Base Base) (entries A) p = 0
  simp only [Set.forall_mem_image, eval₂_map]
  rfl

def fr (h : IsConnectedUnipotent U) : U →* U :=
  ((Matrix.GeneralLinearGroup.map (frobenius Base 2)).comp U.subtype).codRestrict U (by
    intro x
    obtain ⟨S, hS⟩ := h.2.1
    have hx : mat x ∈ matrixZeros S := hS ▸ (show mat x ∈
      (fun g : Ambient n => g.val) '' (U : Set _) from ⟨x, x.property, rfl⟩)
    let y := Matrix.GeneralLinearGroup.map (frobenius Base 2) x.val
    have hy : y.val ∈ matrixZeros S := by
      intro p hp
      have he := congrArg (frobenius Base 2) (hx p hp)
      have hc : (frobenius Base 2).comp inc = inc := Subsingleton.elim _ _
      rw [eval₂_comp_right, eval₂_map, map_zero] at he
      change eval₂ ((frobenius Base 2).comp inc) _ p = 0 at he
      rw [hc] at he
      exact he
    rw [← hS] at hy
    obtain ⟨z, hz, ez⟩ := hy
    change y ∈ U
    exact (show z = y from Units.ext ez) ▸ hz)

theorem fr_entry (h : IsConnectedUnipotent U) (x : U) (i j : Fin n) :
    mat (fr h x) i j = (mat x i j)^2 := rfl

theorem continuous_fr (h : IsConnectedUnipotent U) : Continuous (fr h) := by
  let P : Mat (Pol Base n) n := Matrix.of fun i j => (X (i,j))^2
  apply inducing_mat.continuous_iff.mpr
  apply ((continuous_eval P).comp inducing_mat.continuous).congr
  intro x
  apply Matrix.ext
  intro i j
  change aeval (entries (mat x)) ((X (i,j))^2) = (mat x i j)^2
  rw [map_pow, aeval_X]
  rfl

theorem fixed_iff (h : IsConnectedUnipotent U) (x : U) :
    fr h x = x ↔ ∃ y : U.comap (extend n), (extend n).subgroupComap U y = x := by
  constructor
  · intro hx
    have he (i j : Fin n) : ∃ b : ZMod 2, inc b = mat x i j := by
      have hh := fr_entry h x i j
      rw [hx, sq] at hh
      rcases mul_eq_zero.mp (show mat x i j * (mat x i j - 1) = 0 by
        rw [mul_sub, ← hh, mul_one, sub_self]) with he | he
      · exact ⟨0, (map_zero inc).trans he.symm⟩
      · exact ⟨1, (map_one inc).trans (sub_eq_zero.mp he).symm⟩
    choose a ha using he
    let A := Matrix.of a
    have hA : inc.mapMatrix A = mat x := Matrix.ext ha
    have hd : A.det ≠ 0 := by
      intro hz
      have hu : (mat x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp x.val.isUnit).ne_zero
      apply hu
      rw [← hA, ← RingHom.map_det, hz, map_zero]
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A hd
    have eg : extend n g = x.val := Units.ext hA
    exact ⟨⟨g, show extend n g ∈ U by rw [eg]; exact x.property⟩, Subtype.ext eg⟩
  · rintro ⟨y, rfl⟩
    apply mat_inj
    apply Matrix.ext
    intro i j
    change (frobenius Base 2).comp inc (y.val.val i j) = inc (y.val.val i j)
    rw [show (frobenius Base 2).comp inc = inc from Subsingleton.elim _ _]

end
end
end DihedralObstruction

/- Constructible images on geometric points -/

open MvPolynomial TopologicalSpace Topology Set

namespace DihedralObstruction

variable {K σ R : Type} [Field K] [IsAlgClosed K] [Finite σ]
    [CommRing R] [Algebra K R] [IsNoetherianRing R]

theorem image_on_points (S : Set (MvPolynomial σ K)) (f : R →ₐ[K] MvPolynomial σ K) :
    ∃ W : Set (PrimeSpectrum R), IsConstructible W ∧
      ∀ y : PrimeSpectrum R, y.asIdeal.IsMaximal →
        (y ∈ W ↔ ∃ x : σ → K, (∀ p ∈ S, aeval x p = 0) ∧
          PrimeSpectrum.comap f.toRingHom (pointToPoint x) = y) := by
  have hft : f.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K R)
    rw [show f.toRingHom.comp (algebraMap K R) = algebraMap K (MvPolynomial σ K) from
      RingHom.ext f.commutes]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hz : IsConstructible (PrimeSpectrum.zeroLocus S) := by
    apply IsConstructible.of_compl
    exact (NoetherianSpace.isCompact _).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus S).isOpen_compl
  refine ⟨_, PrimeSpectrum.isConstructible_comap_image
    (RingHom.FinitePresentation.of_finiteType.mp hft) hz, ?_⟩
  intro y hy
  constructor
  · rintro ⟨z,hz',e⟩
    obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal z.asIdeal z.isPrime.ne_top
    obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hI
    refine ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff _ _).mp (hle (hz' hp)), ?_⟩
    apply PrimeSpectrum.ext
    symm
    apply hy.eq_of_le (PrimeSpectrum.isPrime _).ne_top
    rw [← e, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_mono hle
  · rintro ⟨x,hx,e⟩
    exact ⟨pointToPoint x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp), e⟩

theorem dichotomy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} (hs : IsPreirreducible s) (hne : s.Nonempty)
    {f : X → Y} (hf : Continuous f) {W : Set Y} (hw : IsConstructible W) :
    ∃ o : Set X, IsOpen o ∧ (s ∩ o).Nonempty ∧
      (s ∩ o ⊆ f ⁻¹' W ∨ s ∩ o ⊆ (f ⁻¹' W)ᶜ) := by
  induction hw using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases h : (s ∩ f ⁻¹' U).Nonempty
    · exact ⟨_, hU.preimage hf, h, Or.inl inter_subset_right⟩
    · exact ⟨univ, isOpen_univ, by simpa using hne, Or.inr fun x hx hx' => h ⟨x,hx.1,hx'⟩⟩
  | union A _ B _ ha hb =>
    obtain ⟨u,hu,hnu,hu'⟩ := ha
    obtain ⟨v,hv,hnv,hv'⟩ := hb
    refine ⟨u ∩ v, hu.inter hv, hs u v hu hv hnu hnv, ?_⟩
    rw [preimage_union]
    rcases hu' with hu' | hu'
    · exact Or.inl fun x hx => Or.inl (hu' ⟨hx.1,hx.2.1⟩)
    rcases hv' with hv' | hv'
    · exact Or.inl fun x hx => Or.inr (hv' ⟨hx.1,hx.2.2⟩)
    exact Or.inr fun x hx h => h.elim (hu' ⟨hx.1,hx.2.1⟩) (hv' ⟨hx.1,hx.2.2⟩)
  | compl A _ ha =>
    obtain ⟨u,hu,hnu,hu'⟩ := ha
    exact ⟨u,hu,hnu, by rw [preimage_compl, compl_compl]; exact hu'.symm⟩

noncomputable def linePt (a : K) : PrimeSpectrum (Polynomial K) :=
  ⟨RingHom.ker (Polynomial.evalRingHom a), (RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom a)
    (fun x => ⟨Polynomial.C x, Polynomial.eval_C⟩)).isPrime⟩

omit [IsAlgClosed K] in
theorem lineMax (a : K) : (linePt a).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom a)
    (fun x => ⟨Polynomial.C x, Polynomial.eval_C⟩)

omit [IsAlgClosed K] in
theorem line_dichotomy {W : Set (PrimeSpectrum (Polynomial K))} (hw : IsConstructible W) :
    (linePt ⁻¹' W).Finite ∨ (linePt ⁻¹' W)ᶜ.Finite := by
  induction hw using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp (isClosed_compl_iff.mpr hU)
    by_cases h : ∃ p ∈ S, p ≠ 0
    · obtain ⟨p,hp,hn⟩ := h
      right
      rw [← preimage_compl, hS]
      exact (Polynomial.finite_setOfPred_isRoot hn).subset (fun _ hx => hx hp)
    · left
      apply finite_empty.subset
      intro x hx
      have hc : linePt x ∈ Uᶜ := by
        rw [hS]
        intro p hp
        rw [show p = 0 by exact Classical.byContradiction fun hn => h ⟨p,hp,hn⟩]
        exact Ideal.zero_mem _
      exact (hc hx).elim
  | union A _ B _ ha hb =>
    rw [preimage_union, compl_union]
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl (ha.union hb)
      · exact Or.inr (hb.subset inter_subset_right)
    · exact Or.inr (ha.subset inter_subset_left)
  | compl A _ ha =>
    rw [preimage_compl, compl_compl]
    exact ha.symm

theorem line_image (S : Set (MvPolynomial σ K)) (P : MvPolynomial σ K) :
    let V := {x : σ → K | ∀ p ∈ S, aeval x p = 0}
    let T := (fun x : σ → K => aeval x P) '' V
    T.Finite ∨ Tᶜ.Finite := by
  intro V T
  obtain ⟨W,hw,he⟩ := image_on_points S (Polynomial.aeval P)
  have hT : T = linePt ⁻¹' W := by
    ext a
    rw [mem_preimage, he _ (lineMax a)]
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x,hx,PrimeSpectrum.ext ?_⟩
      have hc : (aeval x).comp (Polynomial.aeval P) =
          Polynomial.aeval (aeval x P) := by ext; simp
      apply Ideal.ext
      intro p
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      rw [show (pointToPoint (k := K) x).asIdeal = vanishingIdeal K {x} from rfl,
        mem_vanishingIdeal_singleton_iff]
      change aeval x (Polynomial.aeval P p) = 0 ↔ Polynomial.eval (aeval x P) p = 0
      rw [← Polynomial.coe_aeval_eq_eval, ← hc]
      rfl
    · rintro ⟨x,hx,e⟩
      refine ⟨x,hx,?_⟩
      have hm : Polynomial.X - Polynomial.C a ∈ (linePt a).asIdeal := by
        change Polynomial.eval a _ = 0
        simp
      rw [← e, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
        show (pointToPoint (k := K) x).asIdeal = vanishingIdeal K {x} from rfl,
        mem_vanishingIdeal_singleton_iff] at hm
      change aeval x (Polynomial.aeval P (Polynomial.X - Polynomial.C a)) = 0 at hm
      simpa [sub_eq_zero] using hm
  rw [hT]
  exact line_dichotomy hw

end DihedralObstruction

/- The first nonzero entry above the diagonal -/

open TopologicalSpace MvPolynomial OMA.S_mo_69397 Set
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}

noncomputable local instance coordinateTop : TopologicalSpace U := groupTop U
noncomputable local instance coordinateMatTop : TopologicalSpace (Mat Base n) := zariskiMatrix Base n

theorem closed_level (P : Pol Base n) (a : Base) :
    IsClosed {x : U | aeval (entries (mat x)) P = a} := by
  have he : {x : U | aeval (entries (mat x)) P = a} =
      mat ⁻¹' (matrixZeros {P - C a} : Set (Mat Base n)) := by
    ext x
    change aeval (entries (mat x)) P = a ↔
      ∀ p ∈ ({P - C a} : Set (Pol Base n)), aeval (entries (mat x)) p = 0
    simp [sub_eq_zero]
  rw [he]
  exact (closed_zeros _).preimage inducing_mat.continuous

theorem mat_image_closed (h : IsConnectedUnipotent U) {V : Set U} (hc : IsClosed V) :
    IsClosed (mat '' V) :=
  (show Topology.IsClosedEmbedding (mat (U := U)) from
    ⟨⟨inducing_mat,mat_inj⟩,closed_range_mat h⟩).isClosed_iff_image_isClosed.mp hc

theorem poly_range (h : IsConnectedUnipotent U) {V : Set U} (hc : IsClosed V)
    (P : Pol Base n) :
    let T := (fun x => aeval (entries (mat x)) P) '' V
    T.Finite ∨ Tᶜ.Finite := by
  intro T
  obtain ⟨S,hS⟩ := mat_closed_iff.mp (mat_image_closed h hc)
  have ht : T = (fun x : Fin n × Fin n → Base => aeval x P) ''
      {x | ∀ p ∈ S, aeval x p = 0} := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨entries (mat x), show mat x ∈ (matrixZeros S : Set (Mat Base n)) by
        rw [← hS]; exact ⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      let A : Mat Base n := Matrix.of (fun i j => x (i,j))
      have ha : A ∈ matrixZeros S := hx
      rw [← hS] at ha
      obtain ⟨y,hy,ey⟩ := ha
      exact ⟨y,hy,by change aeval (entries (mat y)) P = _; rw [ey]; rfl⟩
  rw [ht]
  exact line_image S P

theorem poly_onto (h : IsConnectedUnipotent U) {H : Subgroup U}
    (hc : IsClosed (H : Set U)) (hi : IsPreirreducible (H : Set U)) (P : Pol Base n)
    (f : U → Base) (hf : ∀ x, f x = aeval (entries (mat x)) P)
    (ha : ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x + f y)
    (hn : ∃ x ∈ H, f x ≠ 0) : ∀ a, ∃ x ∈ H, f x = a := by
  have h0 : f 1 = 0 := by simpa using (ha 1 H.one_mem 1 H.one_mem).symm
  have he := poly_range h hc P
  rw [← show f = _ from funext hf] at he
  rcases he with hfin | hfin
  · exfalso
    have hco (a : Base) : IsClosed {x | f x = a} := by
      rw [show f = _ from funext hf]
      exact closed_level P a
    have hv : IsClosed (⋃ a ∈ f '' (H : Set U) \ {0}, {x | f x = a}) :=
      hfin.sdiff.isClosed_biUnion (fun a _ => hco a)
    have hs : (H : Set U) ⊆ {x | f x = 0} ∪
        ⋃ a ∈ f '' (H : Set U) \ {0}, {x | f x = a} := by
      intro x hx
      by_cases e : f x = 0
      · exact Or.inl e
      exact Or.inr (mem_iUnion₂.mpr ⟨f x,⟨⟨x,hx,rfl⟩,e⟩,rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hi _ _ (hco 0) hv hs with h1 | h1
    · obtain ⟨x,hx,hne⟩ := hn
      exact hne (h1 hx)
    · obtain ⟨a,ha',he'⟩ := mem_iUnion₂.mp (h1 H.one_mem)
      exact ha'.2 ((show f 1 = a from he').symm.trans h0)
  intro a
  obtain ⟨b,_,hb⟩ := infinite_univ.exists_notMem_finite
    (hfin.union (hfin.image (fun z => a - z)))
  have hb' : b ∈ f '' (H : Set U) := by
    by_contra hh
    exact hb (Or.inl hh)
  have hc' : a - b ∈ f '' (H : Set U) := by
    by_contra hh
    exact hb (Or.inr ⟨a-b,hh,sub_sub_cancel _ _⟩)
  obtain ⟨x,hx,ex⟩ := hb'
  obtain ⟨y,hy,ey⟩ := hc'
  exact ⟨x*y,H.mul_mem hx hy,by rw [ha x hx y hy, ex, ey, add_sub_cancel]⟩

theorem first_coordinate (h : IsConnectedUnipotent U) (H : Subgroup U) (hn : H ≠ ⊥) :
    ∃ i j : Fin n, i < j ∧ (∃ x ∈ H, mat x i j ≠ 0) ∧
      (∀ x ∈ H, ∀ g : U, mat (x*g) i j = mat x i j + mat g i j) ∧
      (∀ g : U, ∀ x ∈ H, mat (g*x) i j = mat g i j + mat x i j) := by
  classical
  let p (d : ℕ) := ∃ i j : Fin n, i < j ∧ j.val - i.val = d ∧ ∃ x ∈ H, mat x i j ≠ 0
  have hex : ∃ d, p d := by
    by_contra hno
    apply hn
    apply le_bot_iff.mp
    intro x hx
    change x = 1
    apply mat_inj
    change mat x = (1 : Mat Base n)
    ext i j
    rw [Matrix.one_apply]
    split_ifs with he
    · subst j
      exact (unitriangular h x).1 i
    rcases lt_or_gt_of_ne he with hl | hl
    · exact Classical.byContradiction fun hm => hno ⟨_,i,j,hl,rfl,x,hx,hm⟩
    exact (unitriangular h x).2 i j hl
  obtain ⟨i,j,hij,hd,hx⟩ := Nat.find_spec hex
  have hm (x y : U) (hxy : x ∈ H ∨ y ∈ H) :
      mat (x*y) i j = mat x i j + mat y i j := by
    change (mat x * mat y) i j = _
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n)))]
    · rw [Finset.sum_pair hij.ne, (unitriangular h x).1, (unitriangular h y).1,
        one_mul,mul_one,add_comm]
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    rcases lt_or_gt_of_ne hk.1 with hl | hl
    · rw [(unitriangular h x).2 i k hl, zero_mul]
    rcases lt_or_gt_of_ne hk.2 with hr | hr
    · rcases hxy with h1 | h1
      · have hz : mat x i k = 0 := Classical.byContradiction fun hh =>
          Nat.find_min hex (show k.val - i.val < Nat.find hex by omega) ⟨i,k,hl,rfl,x,h1,hh⟩
        rw [hz,zero_mul]
      · have hz : mat y k j = 0 := Classical.byContradiction fun hh =>
          Nat.find_min hex (show j.val - k.val < Nat.find hex by omega) ⟨k,j,hr,rfl,y,h1,hh⟩
        rw [hz,mul_zero]
    rw [(unitriangular h y).2 k j hr, mul_zero]
  exact ⟨i,j,hij,hx,fun x ha g => hm x g (.inl ha), fun g x ha => hm g x (.inr ha)⟩

end DihedralObstruction

/- Irreducibility from separate continuity of translations -/

open TopologicalSpace Set
open scoped Pointwise commutatorElement

namespace DihedralObstruction

variable {G : Type} [Group G] [TopologicalSpace G]

def RegularWords (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {f : G → G}, Word f → Continuous f

namespace RegularWords

variable (hw : RegularWords G)
include hw

theorem left (a : G) : Continuous fun x : G => a * x := hw ((Word.const a).mul .var)

theorem right (a : G) : Continuous fun x : G => x * a := hw (Word.var.mul (.const a))

theorem prod {s t : Set G} (hs : IsPreirreducible s) (ht : IsPreirreducible t) :
    IsPreirreducible (s * t) := by
  rintro u v hu hv ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ ⟨_, ⟨c, hc, d, hd, rfl⟩, hcd⟩
  obtain ⟨x, hx, hxb, hxd⟩ := hs _ _ (hu.preimage (hw.right b)) (hv.preimage (hw.right d))
    ⟨a, ha, hab⟩ ⟨c, hc, hcd⟩
  obtain ⟨y, hy, hxy, hxy'⟩ := ht _ _ (hu.preimage (hw.left x)) (hv.preimage (hw.left x))
    ⟨b, hb, hxb⟩ ⟨d, hd, hxd⟩
  exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, hxy, hxy'⟩

theorem component_max {s : Set G} (hs : IsPreirreducible s) (h : 1 ∈ s) :
    s ⊆ irreducibleComponent (1 : G) := by
  let T := irreducibleComponent (1 : G)
  have hT := irreducibleComponent_mem_irreducibleComponents (1 : G)
  have h1 : (1 : G) ∈ T := mem_irreducibleComponent
  have hle : T ⊆ T * s := fun x hx => ⟨x, hx, 1, h, mul_one _⟩
  have hprod : T * s ⊆ T := hT.2 ⟨⟨1, hle h1⟩, hw.prod hT.1.2 hs⟩ hle
  exact fun x hx => hprod ⟨1, h1, x, hx, one_mul _⟩

def identitySubgroup : Subgroup G where
  carrier := irreducibleComponent (1 : G)
  one_mem' := mem_irreducibleComponent
  mul_mem' := by
    let T := irreducibleComponent (1 : G)
    have ht : IsPreirreducible T := isIrreducible_irreducibleComponent.2
    have ho : (1 : G) ∈ T := mem_irreducibleComponent
    exact fun a b ha hb => hw.component_max (hw.prod ht ht)
      ⟨1, ho, 1, ho, mul_one _⟩ ⟨a, ha, b, hb, rfl⟩
  inv_mem' := by
    have ht : IsPreirreducible (irreducibleComponent (1 : G)) :=
      isIrreducible_irreducibleComponent.2
    exact fun a ha => hw.component_max (ht.image _ (hw Word.var.inv).continuousOn)
      ⟨1, mem_irreducibleComponent, inv_one⟩ ⟨a, ha, rfl⟩

theorem component_clopen [NoetherianSpace G] :
    IsClopen (irreducibleComponent (1 : G)) := by
  obtain ⟨o, ho, ⟨a, ha⟩, h⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
      (irreducibleComponent_mem_irreducibleComponents (1 : G))
  refine ⟨isClosed_irreducibleComponent, isOpen_iff_forall_mem_open.mpr ?_⟩
  intro x hx
  refine ⟨_, ?_, ho.preimage (hw.left (a * x⁻¹)), ?_⟩
  · intro y hy
    have hm := hw.identitySubgroup.mul_mem (hw.identitySubgroup.inv_mem
      (hw.identitySubgroup.mul_mem (h ha) (hw.identitySubgroup.inv_mem hx))) (h hy)
    exact (inv_mul_cancel_left (a * x⁻¹) y) ▸ hm
  · change a * x⁻¹ * x ∈ o
    simpa using ha

theorem irreducible [NoetherianSpace G] (hc : IsPreconnected (univ : Set G)) :
    IsPreirreducible (univ : Set G) := by
  have he := hc.subset_isClopen hw.component_clopen ⟨1, mem_univ _, mem_irreducibleComponent⟩
  rw [he.antisymm (subset_univ _)]
  exact isIrreducible_irreducibleComponent.2

end RegularWords
end DihedralObstruction

/- Identity components of subgroups -/

open TopologicalSpace Set
open scoped Pointwise commutatorElement

namespace DihedralObstruction

variable {G : Type} [Group G] [TopologicalSpace G]

namespace RegularWords
variable (hw : RegularWords G)
include hw

theorem subgroup (H : Subgroup G) : RegularWords H := by
  intro f w
  have he : ∃ g : G → G, Word g ∧ ∀ x : H, g x = (f x).val := by
    induction w with
    | var => exact ⟨id, .var, fun _ => rfl⟩
    | const a => exact ⟨_, .const a.val, fun _ => rfl⟩
    | mul _ _ ih ik =>
      obtain ⟨g,hg,hg'⟩ := ih
      obtain ⟨k,hk,hk'⟩ := ik
      exact ⟨_, hg.mul hk, fun x => by rw [hg', hk']; rfl⟩
    | inv _ ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      exact ⟨_, hg.inv, fun x => by rw [hg']; rfl⟩
  obtain ⟨g,hg,hg'⟩ := he
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (((hw hg).comp continuous_subtype_val).congr hg')

theorem irr_subgroup [NoetherianSpace G] (H : Subgroup G)
    (hc : IsPreconnected (H : Set G)) : IsPreirreducible (H : Set G) := by
  have : NoetherianSpace H := NoetherianSpace.set (H : Set G)
  have eq : (Subtype.val : H → G) '' univ = (H : Set G) := by simp
  rw [← eq, Topology.IsInducing.subtypeVal.isPreconnected_image] at hc
  rw [← eq]
  exact (irreducible (G := H) (hw.subgroup H) hc).image _ continuous_subtype_val.continuousOn

theorem finite_cosets [NoetherianSpace G] (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    ∃ S : Set G, S.Finite ∧ ∀ x : G, ∃ a ∈ S, a⁻¹ * x ∈ H := by
  let U (a : G) := (fun x => a⁻¹ * x) ⁻¹' (H : Set G)
  obtain ⟨t,ht⟩ := (NoetherianSpace.isCompact (univ : Set G)).elim_finite_subcover U
    (fun a => ho.preimage (hw.left _)) (fun x _ => mem_iUnion.mpr
      ⟨x, show x⁻¹ * x ∈ H by simp⟩)
  refine ⟨t,t.finite_toSet, fun x => ?_⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨i,hi,hi'⟩

theorem finite_component [NoetherianSpace G] : hw.identitySubgroup.FiniteIndex := by
  obtain ⟨S,hS,h⟩ := hw.finite_cosets hw.identitySubgroup hw.component_clopen.2
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  have : Finite S := hS
  apply Finite.of_surjective (fun x : S => (x.val : G ⧸ hw.identitySubgroup))
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨a,ha,hax⟩ := h x
  exact ⟨⟨a,ha⟩,QuotientGroup.eq.mpr hax⟩

theorem component_preserved {f : G → G} (hf : Continuous f) (he : f 1 = 1)
    {x : G} (hx : x ∈ hw.identitySubgroup) : f x ∈ hw.identitySubgroup :=
  hw.component_max (isIrreducible_irreducibleComponent.2.image f hf.continuousOn)
    ⟨1, mem_irreducibleComponent, he⟩ ⟨x,hx,rfl⟩

theorem component_normal : hw.identitySubgroup.Normal where
  conj_mem x hx g := hw.component_preserved
    (hw (((Word.const g).mul .var).mul (.const g⁻¹))) (by simp) hx

def part (H : Subgroup G) : Subgroup G :=
  (identitySubgroup (G := H) (hw.subgroup H)).map H.subtype

theorem part_le (H : Subgroup G) : hw.part H ≤ H := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem part_closed (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    IsClosed (hw.part H : Set G) :=
  hc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp isClosed_irreducibleComponent

theorem part_irr (H : Subgroup G) : IsPreirreducible (hw.part H : Set G) :=
  (isIrreducible_irreducibleComponent (x := (1 : H))).2.image _ continuous_subtype_val.continuousOn

theorem part_max [NoetherianSpace G] {H : Subgroup G} {s : Set G} (hc : IsPreconnected s)
    (ho : 1 ∈ s) (hs : s ⊆ H) : s ⊆ hw.part H := by
  have : NoetherianSpace H := NoetherianSpace.set (H : Set G)
  let T := (Subtype.val : H → G) ⁻¹' s
  have he : (Subtype.val : H → G) '' T = s :=
    image_preimage_eq_of_subset (by simpa using hs)
  have ht : IsPreconnected T := Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    (he.symm ▸ hc : IsPreconnected ((Subtype.val : H → G) '' T))
  have hi := ht.subset_isClopen (component_clopen (G := H) (hw.subgroup H))
    ⟨1, ho, mem_irreducibleComponent⟩
  exact fun x hx => ⟨⟨x,hs hx⟩,hi (show (⟨x,hs hx⟩ : H) ∈ T from hx),rfl⟩

theorem part_maps [NoetherianSpace G] {H J : Subgroup G} {f : G → G}
    (hf : Continuous f) (he : f 1 = 1) (h : ∀ x ∈ H, f x ∈ J) :
    ∀ x ∈ hw.part H, f x ∈ hw.part J := by
  have hi := ((hw.part_irr H).image f hf.continuousOn).isPreconnected
  exact fun x hx => hw.part_max hi ⟨1,(hw.part H).one_mem,he⟩
    (image_subset_iff.mpr fun y hy => h y (hw.part_le H hy)) ⟨x,hx,rfl⟩

theorem part_normal [NoetherianSpace G] (H : Subgroup G) [H.Normal] : (hw.part H).Normal where
  conj_mem x hx g := hw.part_maps (hw (((Word.const g).mul .var).mul (.const g⁻¹)))
    (by simp) (fun y hy => Subgroup.Normal.conj_mem inferInstance y hy g) x hx

end RegularWords
end DihedralObstruction

/- Fixed points in a commuting square and lifting through a normal subgroup -/

namespace DihedralObstruction

section

variable {G H J : Type} [Group G] [Group H] [Group J]

theorem card_kernel_comp (p : G →* H) (q : H →* J) (hp : Function.Surjective p) :
    Nat.card (q.comp p).ker = Nat.card p.ker * Nat.card q.ker := by
  choose s hs using hp
  let e : (q.comp p).ker ≃ p.ker × q.ker :=
    { toFun := fun x =>
        (⟨x.val * (s (p x.val))⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]⟩, ⟨p x.val, x.property⟩)
      invFun := fun y => ⟨y.1.val * s y.2.val, by
        change q (p _) = 1
        rw [map_mul, hs, show p y.1.val = 1 from y.1.property, one_mul]
        exact y.2.property⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext <;> apply Subtype.ext
        · change a.val * s b.val * (s (p (a.val * s b.val)))⁻¹ = a.val
          rw [map_mul, hs, show p a.val = 1 from a.property, one_mul, mul_inv_cancel_right]
        · change p (a.val * s b.val) = b.val
          rw [map_mul, hs, show p a.val = 1 from a.property, one_mul] }
  rw [Nat.card_congr e, Nat.card_prod]

theorem card_kernel_square (p : G →* H) (L : G →* G) (T : H →* H)
    (hp : Function.Surjective p) (hL : Function.Surjective L) [Finite p.ker]
    (comm : ∀ x, p (L x) = T (p x)) : Nat.card L.ker = Nat.card T.ker := by
  have he : p.comp L = T.comp p := MonoidHom.ext comm
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := p.ker))
  rw [mul_comm, ← card_kernel_comp L p hL, he, card_kernel_comp p T hp]

def fixedSub (F : G →* G) : Subgroup G where
  carrier := {x | F x = x}
  one_mem' := map_one _
  mul_mem' := fun {a b} ha hb => (map_mul F a b).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := fun {a} ha => (map_inv F a).trans (congrArg Inv.inv ha)

def LangOnto (F : G →* G) : Prop := ∀ y, ∃ x, F x = x * y

theorem lang_lift (F : G →* G) (f : H →* H) (p : G →* H)
    (hp : Function.Surjective p) (comm : ∀ x, p (F x) = f (p x))
    (hk : ∀ z ∈ p.ker, ∃ k ∈ p.ker, F k = k * z) (x : H) (y : G)
    (hx : f x = x * p y) : ∃ a : G, p a = x ∧ F a = a * y := by
  obtain ⟨a,rfl⟩ := hp x
  have hz : a * y * (F a)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, comm, hx, map_mul, mul_inv_cancel]
  obtain ⟨k,hk',he⟩ := hk _ hz
  refine ⟨k * a, ?_, ?_⟩
  · rw [map_mul, show p k = 1 from hk', one_mul]
  · rw [map_mul, he]
    group

theorem lang_extension (F : G →* G) (f : H →* H) (p : G →* H)
    (hp : Function.Surjective p) (comm : ∀ x, p (F x) = f (p x))
    (hk : ∀ z ∈ p.ker, ∃ k ∈ p.ker, F k = k * z) (hf : LangOnto f) :
    LangOnto F := by
  intro y
  obtain ⟨x,hx⟩ := hf (p y)
  obtain ⟨a,_,ha⟩ := lang_lift F f p hp comm hk x y hx
  exact ⟨a,ha⟩

theorem card_fixed_extension (F : G →* G) (f : H →* H) (p : G →* H)
    (hp : Function.Surjective p) (comm : ∀ x, p (F x) = f (p x))
    (hk : ∀ z ∈ p.ker, ∃ k ∈ p.ker, F k = k * z) :
    Nat.card (fixedSub F) = Nat.card ↥(fixedSub F ⊓ p.ker) * Nat.card (fixedSub f) := by
  let q : fixedSub F →* fixedSub f :=
    (p.comp (fixedSub F).subtype).codRestrict _ (fun x => show f (p x.val) = p x.val from
      (comm _).symm.trans (congrArg p x.property))
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,ha,hx⟩ := lang_lift F f p hp comm hk x.val 1
      (by rw [map_one, mul_one]; exact x.property)
    exact ⟨⟨a, hx.trans (mul_one a)⟩, Subtype.ext ha⟩
  let e : q.ker ≃ ↥(fixedSub F ⊓ p.ker) :=
    { toFun := fun a => ⟨a.val.val, a.val.property,
        show p a.val.val = 1 from congrArg Subtype.val (show q a.val = 1 from a.property)⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, show q _ = 1 from Subtype.ext a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← q.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hq,
    Nat.card_congr e, Subgroup.card_top]

end
end DihedralObstruction

/- Counting fixed points on a finite cover of the additive group -/

namespace DihedralObstruction

variable {Q A : Type} [CommGroup Q] [CommGroup A]

def langHom (F : Q →* Q) : Q →* Q where
  toFun x := x⁻¹ * F x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, mul_inv_rev]; ac_rfl

theorem langHom_surjective (F : Q →* Q) :
    Function.Surjective (langHom F) ↔ LangOnto F := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h y
    exact ⟨x, inv_mul_eq_iff_eq_mul.mp hx⟩
  · intro h y
    obtain ⟨x,hx⟩ := h y
    exact ⟨x, inv_mul_eq_iff_eq_mul.mpr hx⟩

theorem langHom_ker (F : Q →* Q) : (langHom F).ker = fixedSub F := by
  ext x
  change x⁻¹ * F x = 1 ↔ F x = x
  rw [inv_mul_eq_iff_eq_mul, mul_one]

theorem card_fixed_isogeny (F : Q →* Q) (T : A →* A) (p : Q →* A)
    (hp : Function.Surjective p) [Finite p.ker] (hf : LangOnto F)
    (hc : ∀ x, p (F x) = T (p x)) :
    Nat.card (fixedSub F) = Nat.card (fixedSub T) := by
  rw [← langHom_ker, ← langHom_ker]
  apply card_kernel_square p _ _ hp ((langHom_surjective F).mpr hf)
  intro x
  change p (x⁻¹ * F x) = (p x)⁻¹ * T (p x)
  rw [map_mul, map_inv, hc]

variable {K : Type} [Field K] [CharP K 2]

noncomputable def lineF (K : Type) [Field K] [CharP K 2] :
    Multiplicative K →* Multiplicative K :=
  (frobenius K 2).toAddMonoidHom.toMultiplicative

theorem card_fixed_line : Nat.card (fixedSub (lineF K)) = 2 := by
  let f : Bool → fixedSub (lineF K) := fun b =>
    ⟨Multiplicative.ofAdd (if b then 1 else 0), by
      change frobenius K 2 (if b then 1 else 0) = (if b then 1 else 0)
      cases b <;> simp⟩
  have hi : Function.Injective f := by
    intro a b he
    have e := congrArg (fun x : fixedSub (lineF K) => x.val.toAdd) he
    cases a <;> cases b <;> simp [f] at e ⊢
  have hs : Function.Surjective f := by
    intro x
    have he : x.val.toAdd ^ 2 = x.val.toAdd := x.property
    have hz : x.val.toAdd * (x.val.toAdd - 1) = 0 := by
      rw [mul_sub, ← sq, he, mul_one, sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨false,Subtype.ext (congrArg Multiplicative.ofAdd h.symm)⟩
    · exact ⟨true,Subtype.ext (congrArg Multiplicative.ofAdd (sub_eq_zero.mp h).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  simp

theorem curve_count (F : Q →* Q) (p : Q →* Multiplicative K)
    (hp : Function.Surjective p) [Finite p.ker] (hf : LangOnto F)
    (hc : ∀ x, (p (F x)).toAdd = (p x).toAdd ^ 2) :
    Nat.card (fixedSub F) = 2 :=
  (card_fixed_isogeny F (lineF K) p hp hf hc).trans card_fixed_line

end DihedralObstruction

/- Polynomial images and finite covers by cosets -/

open TopologicalSpace MvPolynomial OMA.S_mo_69397 Set
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}

noncomputable local instance langimageTop : TopologicalSpace U := groupTop U
noncomputable local instance langimageMatTop : TopologicalSpace (Mat Base n) := zariskiMatrix Base n

theorem point_inj {A B : Mat Base n} (he : point A = point B) : A = B := by
  apply Matrix.ext
  intro i j
  have h : X (i,j) - C (A i j) ∈ (point A).asIdeal := by
    apply (mem_vanishingIdeal_singleton_iff (entries A) _).mpr
    rw [map_sub, aeval_X, aeval_C]
    exact sub_self _
  rw [he] at h
  have e := (mem_vanishingIdeal_singleton_iff (entries B) _).mp h
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at e
  exact e.symm

theorem comap_point (P : Mat (Pol Base n) n) (A : Mat Base n) :
    PrimeSpectrum.comap (bind₁ (entries P)).toRingHom (point A) = point (evaluate A P) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro p
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change bind₁ (entries P) p ∈ (vanishingIdeal Base {entries A} : Ideal (Pol Base n)) ↔
    p ∈ (vanishingIdeal Base {entries (evaluate A P)} : Ideal (Pol Base n))
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff, aeval_bind₁]
  rfl

theorem image_dichotomy (h : IsConnectedUnipotent U) {H : Subgroup U}
    (hc : IsClosed (H : Set U)) (hi : IsPreirreducible (H : Set U))
    (g : U → U) (P : Mat (Pol Base n) n)
    (he : ∀ x : U, evaluate (mat x) P = mat (g x)) :
    ∃ o : Set U, IsOpen o ∧ ((H : Set U) ∩ o).Nonempty ∧
      ((H : Set U) ∩ o ⊆ g '' (H : Set U) ∨ (H : Set U) ∩ o ⊆ (g '' (H : Set U))ᶜ) := by
  obtain ⟨S,hS⟩ := mat_closed_iff.mp (mat_image_closed h hc)
  obtain ⟨W,hw,hw'⟩ := image_on_points S (bind₁ (entries P))
  have hW : g '' (H : Set U) = (point ∘ mat) ⁻¹' W := by
    ext x
    have hm : (point (mat x)).asIdeal.IsMaximal :=
      inferInstanceAs (vanishingIdeal Base {entries (mat x)} : Ideal (Pol Base n)).IsMaximal
    rw [mem_preimage,Function.comp_apply,hw' _ hm]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' : mat y ∈ (matrixZeros S : Set (Mat Base n)) := by rw [← hS]; exact ⟨y,hy,rfl⟩
      exact ⟨entries (mat y),hy',(comap_point P (mat y)).trans (congrArg point (he y))⟩
    · rintro ⟨a,ha,ea⟩
      let A : Mat Base n := Matrix.of (fun i j => a (i,j))
      have hm' : A ∈ matrixZeros S := ha
      rw [← hS] at hm'
      obtain ⟨y,hy,ey⟩ := hm'
      change PrimeSpectrum.comap _ (point A) = point (mat x) at ea
      rw [← ey,comap_point,he] at ea
      exact ⟨y,hy,mat_inj (point_inj ea)⟩
  rw [hW]
  exact dichotomy hi ⟨1,H.one_mem⟩
    (inducing_point.continuous.comp inducing_mat.continuous) hw

theorem lang_dichotomy (h : IsConnectedUnipotent U) {H : Subgroup U}
    (hc : IsClosed (H : Set U)) (hi : IsPreirreducible (H : Set U)) :
    let T := (fun x => x⁻¹ * fr h x) '' (H : Set U)
    ∃ o : Set U, IsOpen o ∧ ((H : Set U) ∩ o).Nonempty ∧
      ((H : Set U) ∩ o ⊆ T ∨ (H : Set U) ∩ o ⊆ Tᶜ) := by
  obtain ⟨P,hP⟩ := word_polynomial h Word.var.inv
  let R : Mat (Pol Base n) n := Matrix.of (fun i j => (X (i,j))^2)
  apply image_dichotomy h hc hi _ (P * R)
  intro x
  have hR : evaluate (mat x) R = mat (fr h x) := by
    ext i j
    change aeval (entries (mat x)) ((X (i,j))^2) = (mat x i j)^2
    rw [map_pow, aeval_X]
    rfl
  rw [map_mul,hP,hR]
  rfl


theorem cosets_fill {G : Type} [Group G] [TopologicalSpace G] (hw : RegularWords G)
    (H M : Subgroup G) (hi : IsPreirreducible (H : Set G))
    (S : Set G) (hs : S.Finite) (hle : S ⊆ H)
    (hcov : ∀ x ∈ H, ∃ a ∈ S, a⁻¹ * x ∈ M)
    (hd : ∃ o : Set G, IsOpen o ∧ ((H : Set G) ∩ o).Nonempty ∧
      ((H : Set G) ∩ o ⊆ M ∨ (H : Set G) ∩ o ⊆ (M : Set G)ᶜ)) : H ≤ M := by
  classical
  obtain ⟨o,ho,⟨b,hb,bo⟩,hd'⟩ := hd
  have meets (a : G) (ha : a ∈ H) :
      ((H : Set G) ∩ ((fun x => a⁻¹ * x) ⁻¹' o)).Nonempty :=
    ⟨a * b,H.mul_mem ha hb,show a⁻¹ * (a * b) ∈ o by simpa using bo⟩
  rcases hd' with h | h
  · intro a ha
    obtain ⟨x,hx,hxo,hax⟩ := hi _ _ ho (ho.preimage (hw.left a⁻¹))
      ⟨b,hb,bo⟩ (meets a ha)
    have he := M.mul_mem (h ⟨hx,hxo⟩) (M.inv_mem (h ⟨H.mul_mem (H.inv_mem ha) hx,hax⟩))
    change x * (a⁻¹ * x)⁻¹ ∈ M at he
    simpa using he
  exfalso
  let V (a : G) := (fun x => a⁻¹ * x) ⁻¹' o
  have he : ∀ t : Set G, t.Finite → t ⊆ H → ((H : Set G) ∩ ⋂ a ∈ t, V a).Nonempty := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨1,H.one_mem,by simp⟩
    | @insert a t _ ht ih =>
      intro ht'
      rw [biInter_insert]
      exact hi _ _ (ho.preimage (hw.left _))
        (ht.isClosed_biUnion (f := fun a => (V a)ᶜ)
          (fun a _ => (ho.preimage (hw.left a⁻¹)).isClosed_compl) |>.isOpen_compl |>
            fun H' => by simpa only [compl_iUnion, compl_compl] using H')
        (meets a (ht' (mem_insert _ _))) (ih (fun _ hx => ht' (mem_insert_of_mem _ hx)))
  obtain ⟨x,hx,hvx⟩ := he S hs hle
  obtain ⟨a,ha,ham⟩ := hcov x hx
  exact h ⟨H.mul_mem (H.inv_mem (hle ha)) hx,mem_iInter₂.mp hvx a ha⟩ ham

end DihedralObstruction

/- Lifting the Lang map from a quotient with a finite map to the line -/

open TopologicalSpace Set OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

open Polynomial in
theorem artin_schreier {K : Type} [Field K] [IsAlgClosed K] (a : K) :
    ∃ b : K, b^2 - b = a := by
  let P : Polynomial K := Polynomial.X^2 - Polynomial.X - Polynomial.C a
  have hd : P.degree ≠ 0 := by
    intro e
    have he : P.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [e]; decide)
    simp [P,Polynomial.coeff_X_pow,Polynomial.coeff_X] at he
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root P hd
  exact ⟨b,by simpa [P,IsRoot.def,sub_eq_zero] using hb⟩

variable {Q : Type} [CommGroup Q]

theorem lang_cosets (f : Q →* Q) (a : Q →* Multiplicative Base)
    (ha : Function.Surjective a)
    (he : ∀ x, (a (f x)).toAdd = (a x).toAdd ^ 2) (y : Q) :
    ∃ k : a.ker, k.val⁻¹ * y ∈ (langHom f).range := by
  obtain ⟨b,hb⟩ := artin_schreier (a y).toAdd
  obtain ⟨x,hx⟩ := ha (Multiplicative.ofAdd b)
  have hx' : a (langHom f x) = a y := by
    change a (x⁻¹ * f x) = _
    rw [map_mul,map_inv]
    apply Multiplicative.toAdd.injective
    change -(a x).toAdd + (a (f x)).toAdd = _
    rw [he,hx,add_comm,← sub_eq_add_neg]
    exact hb
  refine ⟨⟨y * (langHom f x)⁻¹, ?_⟩, x, ?_⟩
  · rw [MonoidHom.mem_ker,map_mul,map_inv,hx',mul_inv_cancel]
  · change langHom f x = (y * (langHom f x)⁻¹)⁻¹ * y
    group

variable {n : ℕ} {U : Subgroup (Ambient n)}

noncomputable local instance langStepTop : TopologicalSpace U := groupTop U

theorem lang_step (h : IsConnectedUnipotent U) (H : Subgroup U)
    (hc : IsClosed (H : Set U)) (hi : IsPreirreducible (H : Set U))
    (F : H →* H) (hF : ∀ x : H, (F x).val = fr h x.val)
    (p : H →* Q) (f : Q →* Q) (hp : Function.Surjective p)
    (comm : ∀ x, p (F x) = f (p x))
    (a : Q →* Multiplicative Base) [Finite a.ker]
    (ha : Function.Surjective a) (he : ∀ x, (a (f x)).toAdd = (a x).toAdd ^ 2)
    (hk : ∀ z ∈ p.ker, ∃ k ∈ p.ker, F k = k * z) :
    LangOnto F ∧ Nat.card (fixedSub F) = Nat.card ↥(fixedSub F ⊓ p.ker) * 2 := by
  let M := ((langHom f).range.comap p).map H.subtype
  have hM : (M : Set U) = (fun x => x⁻¹ * fr h x) '' (H : Set U) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨b,hb⟩ := (show ∃ b, b⁻¹ * f b = p x from hx)
      obtain ⟨z,_,hz⟩ := lang_lift F f p hp comm hk b x (inv_mul_eq_iff_eq_mul.mp hb)
      exact ⟨z,z.property,by
        change z.val⁻¹ * fr h z.val = x.val
        rw [← hF, hz, Subgroup.coe_mul,inv_mul_cancel_left]⟩
    · rintro ⟨x,hx,rfl⟩
      let z : H := ⟨x,hx⟩
      refine ⟨z⁻¹ * F z, ?_, ?_⟩
      · exact ⟨p z,show (p z)⁻¹ * f (p z) = p (z⁻¹ * F z) by rw [map_mul,map_inv,comm]⟩
      · change z.val⁻¹ * (F z).val = _
        rw [hF]
  choose s hs using (show ∀ y, ∃ x, p x = y from hp)
  let S : Set U := Set.range (fun k : a.ker => (s k.val).val)
  have hle : S ⊆ H := by rintro _ ⟨k,rfl⟩; exact (s k.val).property
  have hcov : ∀ x ∈ H, ∃ b ∈ S, b⁻¹ * x ∈ M := by
    intro x hx
    let z : H := ⟨x,hx⟩
    obtain ⟨k,hk'⟩ := lang_cosets f a ha he (p z)
    refine ⟨_,⟨k,rfl⟩,(s k.val)⁻¹ * z,?_,rfl⟩
    change p ((s k.val)⁻¹ * z) ∈ (langHom f).range
    rwa [map_mul,map_inv,hs]
  have hall : H ≤ M := cosets_fill (fun {_} w => group_words h w) H M hi S
    (finite_range _) hle hcov (by rw [hM]; exact lang_dichotomy h hc hi)
  have onto : LangOnto F := by
    intro y
    have hym : y.val ∈ (M : Set U) := hall y.property
    rw [hM] at hym
    obtain ⟨z,hz,hzy⟩ := hym
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    rw [hF]
    exact inv_mul_eq_iff_eq_mul.mp hzy
  have hf : LangOnto f := by
    intro y
    obtain ⟨x,rfl⟩ := hp y
    obtain ⟨z,hz⟩ := onto x
    exact ⟨p z,by rw [← comm,hz,map_mul]⟩
  exact ⟨onto,by rw [card_fixed_extension F f p hp comm hk,curve_count f a ha hf he]⟩

end DihedralObstruction

/- Quotient by the identity component of the kernel -/

open TopologicalSpace Set OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

variable {G : Type} [Group G] [TopologicalSpace G]

theorem RegularWords.part_cosets (hw : RegularWords G) [NoetherianSpace G] (E : Subgroup G) :
    ∃ S : Set G, S.Finite ∧ S ⊆ E ∧ ∀ x ∈ E, ∃ a ∈ S, a⁻¹ * x ∈ hw.part E := by
  have : NoetherianSpace E := NoetherianSpace.set (E : Set G)
  have hw' : RegularWords E := hw.subgroup E
  obtain ⟨S,hs,h⟩ := hw'.finite_cosets hw'.identitySubgroup hw'.component_clopen.2
  refine ⟨Subtype.val '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  intro x hx
  obtain ⟨a,ha,he⟩ := h ⟨x,hx⟩
  exact ⟨a,⟨a,ha,rfl⟩,_,he,rfl⟩

def LangOn {G : Type} [Group G] (F : G →* G) (H : Subgroup G) :=
  ∀ y ∈ H, ∃ x ∈ H, F x = x * y

noncomputable def countOn {G : Type} [Group G] (F : G →* G) (H : Subgroup G) :=
  Nat.card ↥(fixedSub F ⊓ H)

theorem count_restrict {G : Type} [Group G] {F : G →* G} {H E : Subgroup G} (hl : E ≤ H)
    (T : H →* H) (ht : ∀ x : H, (T x).val = F x.val) :
    Nat.card ↥(fixedSub T ⊓ E.subgroupOf H) = countOn F E := by
  have he : fixedSub T ⊓ E.subgroupOf H = (fixedSub F ⊓ E).subgroupOf H := by
    ext x
    change (T x = x ∧ x.val ∈ E) ↔ (F x.val = x.val ∧ x.val ∈ E)
    rw [← ht, Subtype.val_inj]
  rw [he]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right.trans hl)).toEquiv

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance quotientTop : TopologicalSpace U := groupTop U

theorem quotient_step (h : IsConnectedUnipotent U) (hw : RegularWords U)
    (H E : Subgroup U) (hl : E ≤ H) (hc : IsClosed (H : Set U))
    (hi : IsPreirreducible (H : Set U))
    (hF : ∀ x ∈ H, fr h x ∈ H) (hE : ∀ x ∈ E, fr h x ∈ E)
    (a : H →* Multiplicative Base) (ha : Function.Surjective a)
    (hker : ∀ x : H, a x = 1 ↔ x.val ∈ E)
    (he : ∀ x y : H, fr h x.val = y.val → (a y).toAdd = (a x).toAdd ^ 2)
    (hk : LangOn (fr h) (hw.part E)) :
    LangOn (fr h) H ∧ countOn (fr h) H = countOn (fr h) (hw.part E) * 2 := by
  have : NoetherianSpace U := group_noetherian
  let N := hw.part E
  let B := N.subgroupOf H
  have hn : N ≤ H := (hw.part_le E).trans hl
  have hec (x y : H) : ⁅x,y⁆.val ∈ E := by
    rw [← hker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hnc (x y : H) : ⁅x,y⁆.val ∈ N := by
    have hir := hi.image _ (hw ((Word.const x.val).comm .var)).continuousOn
    apply hw.part_max (H := E) hir.isPreconnected
      ⟨1,H.one_mem,commutatorElement_one_right _⟩ _ ⟨y,y.property,rfl⟩
    exact image_subset_iff.mpr fun z hz => hec x ⟨z,hz⟩
  have hnorm : B.Normal := by
    constructor
    intro x hx g
    rw [show g * x * g⁻¹ = ⁅g,x⁆ * x by rw [commutatorElement_def]; group]
    exact B.mul_mem (hnc g x) hx
  let p := QuotientGroup.mk' B
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  have hcomm (x y : H ⧸ B) : x*y = y*x := by
    obtain ⟨u,rfl⟩ := hp x
    obtain ⟨v,rfl⟩ := hp y
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hnc u v)
  let : CommGroup (H ⧸ B) := { (inferInstance : Group (H ⧸ B)) with mul_comm := hcomm }
  let F : H →* H := ((fr h).comp H.subtype).codRestrict H (fun x => hF x x.property)
  have eF (x : H) : (F x).val = fr h x.val := rfl
  have hfb : B ≤ B.comap F :=
    fun _ hx => hw.part_maps (continuous_fr h) (map_one _) hE _ hx
  let f := QuotientGroup.map B B F hfb
  have comm (x : H) : p (F x) = f (p x) := rfl
  have hba : B ≤ a.ker := fun x hx => (hker x).mpr (hw.part_le E hx)
  let b := QuotientGroup.lift B a hba
  have hb : Function.Surjective b := fun y => by
    obtain ⟨x,rfl⟩ := ha y
    exact ⟨p x,rfl⟩
  have hfin : Finite b.ker := by
    obtain ⟨S,hs,hsE,hcov⟩ := hw.part_cosets E
    have : Finite S := hs
    let v (s : S) : H := ⟨s.val, hl (hsE s.property)⟩
    let w (s : S) : b.ker := ⟨p (v s),(hker _).mpr (hsE s.property)⟩
    apply Finite.of_surjective w
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hp x
    obtain ⟨s,hs',hn'⟩ := hcov y.val ((hker y).mp hx)
    exact ⟨⟨s,hs'⟩,Subtype.ext (QuotientGroup.eq.mpr hn')⟩
  have he' (x : H ⧸ B) : (b (f x)).toAdd = (b x).toAdd ^ 2 := by
    obtain ⟨y,rfl⟩ := hp x
    exact he y (F y) rfl
  have hk' : ∀ z ∈ p.ker, ∃ k ∈ p.ker, F k = k * z := by
    rw [show p.ker = B from QuotientGroup.ker_mk' _]
    intro z hz
    obtain ⟨k,hk1,hk2⟩ := hk z.val hz
    exact ⟨⟨k,hn hk1⟩,hk1,Subtype.ext hk2⟩
  obtain ⟨onto,card⟩ := lang_step h H hc hi F eF p f hp comm b hb he' hk'
  constructor
  · intro y hy
    obtain ⟨x,hx⟩ := onto ⟨y,hy⟩
    exact ⟨x,x.property,congrArg Subtype.val hx⟩
  rw [show p.ker = B from QuotientGroup.ker_mk' _, count_restrict hn F eF] at card
  have hh := count_restrict (F := fr h) (H := H) (E := H) le_rfl F eF
  rw [show H.subgroupOf H = ⊤ by ext x; exact iff_true_intro x.property, inf_top_eq] at hh
  exact hh.symm.trans card

end DihedralObstruction

/- Noetherian induction on closed subgroups -/

open TopologicalSpace MvPolynomial Set OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance inductionTop : TopologicalSpace U := groupTop U

structure Stable (h : IsConnectedUnipotent U) (H : Subgroup U) : Prop where
  closed : IsClosed (H : Set U)
  irr : IsPreirreducible (H : Set U)
  frob : ∀ x ∈ H, fr h x ∈ H

structure LinearEntry (h : IsConnectedUnipotent U) (H : Subgroup U) (u : U → Base) : Prop where
  poly : ∃ P : Pol Base n, ∀ x, u x = aeval (entries (mat x)) P
  add : ∀ x ∈ H, ∀ y ∈ H, u (x*y) = u x + u y
  nonzero : ∃ x ∈ H, u x ≠ 0
  frob : ∀ x ∈ H, u (fr h x) = u x ^ 2

variable {h : IsConnectedUnipotent U} {H : Subgroup U} {u : U → Base}

theorem LinearEntry.zero (hu : LinearEntry h H u) : u 1 = 0 := by
  simpa using (hu.add 1 H.one_mem 1 H.one_mem).symm

def LinearEntry.kernel (hu : LinearEntry h H u) : Subgroup U where
  carrier := {x | x ∈ H ∧ u x = 0}
  one_mem' := ⟨H.one_mem,hu.zero⟩
  mul_mem' := fun {x y} hx hy => ⟨H.mul_mem hx.1 hy.1, by
    rw [hu.add x hx.1 y hy.1,hx.2,hy.2,add_zero]⟩
  inv_mem' := fun {x} hx => ⟨H.inv_mem hx.1, by
    have e := hu.add x hx.1 x⁻¹ (H.inv_mem hx.1)
    rw [mul_inv_cancel,hu.zero,hx.2,zero_add] at e
    exact e.symm⟩

theorem LinearEntry.reduction (hu : LinearEntry h H u) (hh : Stable h H) :
    ∃ L : Subgroup U, Stable h L ∧ L < H ∧
      (∀ s : Set U, IsPreconnected s → 1 ∈ s → s ⊆ hu.kernel → s ⊆ L) ∧
      (L ≤ hu.kernel) ∧
      (LangOn (fr h) L → LangOn (fr h) H ∧ countOn (fr h) H = countOn (fr h) L * 2) := by
  have : NoetherianSpace U := group_noetherian
  have hw : RegularWords U := fun {_} w => group_words h w
  obtain ⟨P,hP⟩ := hu.poly
  have hc : IsClosed (hu.kernel : Set U) := by
    have he : (hu.kernel : Set U) = (H : Set U) ∩ {x | aeval (entries (mat x)) P = 0} :=
      Set.ext fun x => and_congr_right fun _ => by rw [hP]; rfl
    rw [he]
    exact hh.closed.inter (closed_level P 0)
  have hF : ∀ x ∈ hu.kernel, fr h x ∈ hu.kernel :=
    fun x hx => ⟨hh.frob x hx.1,by rw [hu.frob x hx.1,hx.2]; simp⟩
  have hl : hu.kernel ≤ H := fun _ hx => hx.1
  have hlt : hu.kernel < H := by
    obtain ⟨x,hx,hne⟩ := hu.nonzero
    exact lt_of_le_not_ge hl fun he => hne (he hx).2
  refine ⟨hw.part hu.kernel,
    ⟨hw.part_closed _ hc, hw.part_irr _, hw.part_maps (continuous_fr h) (map_one _) hF⟩,
    lt_of_le_of_lt (hw.part_le _) hlt, fun _ => hw.part_max, hw.part_le _, ?_⟩
  let a : H →* Multiplicative Base :=
    { toFun := fun x => Multiplicative.ofAdd (u x.val)
      map_one' := congrArg Multiplicative.ofAdd hu.zero
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (hu.add _ x.property _ y.property) }
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨x,hx,he⟩ := poly_onto h hh.closed hh.irr P u hP hu.add hu.nonzero y.toAdd
    exact ⟨⟨x,hx⟩,congrArg Multiplicative.ofAdd he⟩
  apply quotient_step h hw H hu.kernel hl hh.closed hh.irr hh.frob hF a ha
  · exact fun x => ⟨fun he => ⟨x.property,he⟩,fun he => he.2⟩
  · intro x y he
    change u y.val = u x.val ^ 2
    rw [← he,hu.frob _ x.property]

theorem entry_exists (h : IsConnectedUnipotent U) (hn : H ≠ ⊥) :
    ∃ u, LinearEntry h H u ∧
      (∀ x ∈ H, ∀ g : U, u (x*g) = u x + u g) ∧
      (∀ g : U, ∀ x ∈ H, u (g*x) = u g + u x) := by
  obtain ⟨i,j,_,hne,hl,hr⟩ := first_coordinate h H hn
  exact ⟨fun x => mat x i j,⟨⟨X (i,j),fun x => (aeval_X (R := Base) (entries (mat x)) (i,j)).symm⟩,
    fun x hx y _ => hl x hx y,hne,fun x _ => fr_entry h x i j⟩,hl,hr⟩

/-- Each passage to the connected kernel halves the fixed point count. -/
theorem lang_count (hh : Stable h H) :
    LangOn (fr h) H ∧ ∃ d : ℕ, countOn (fr h) H = 2^d := by
  have : NoetherianSpace U := group_noetherian
  let V : {J : Subgroup U // Stable h J} → Closeds U := fun J => ⟨J.val,J.property.closed⟩
  have wf := InvImage.wf V wellFounded_lt
  let P : {J : Subgroup U // Stable h J} → Prop := fun J =>
    LangOn (fr h) J.val ∧ ∃ d : ℕ, countOn (fr h) J.val = 2^d
  change P ⟨H,hh⟩
  apply wf.induction
  rintro ⟨J,hJ⟩ ih
  by_cases he : J = ⊥
  · subst J
    refine ⟨?_,0,?_⟩
    · intro y hy
      change y = 1 at hy
      exact ⟨1,Subgroup.one_mem _,by simp [hy]⟩
    · change countOn (fr h) ⊥ = _
      simp [countOn]
  obtain ⟨v,hv,_⟩ := entry_exists h he
  obtain ⟨L,hL,hlt,_,_,hstep⟩ := hv.reduction hJ
  obtain ⟨hlang,d,hd⟩ := ih ⟨L,hL⟩ hlt
  obtain ⟨ho,hc⟩ := hstep hlang
  exact ⟨ho,d+1,by rw [pow_succ]; exact hc.trans (congrArg (· * 2) hd)⟩

end DihedralObstruction

/- Successive subgroups with a factor of two in the rational point count -/

open TopologicalSpace MvPolynomial Set OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance sliceTop : TopologicalSpace U := groupTop U

structure Slice (h : IsConnectedUnipotent U) (H L : Subgroup U) : Prop where
  high : Stable h H
  low : Stable h L
  le : L ≤ H
  count : countOn (fr h) H = countOn (fr h) L * 2
  entry : ∃ u : U → Base, ∃ hu : LinearEntry h H u, L ≤ hu.kernel ∧
    ∀ s : Set U, IsPreconnected s → 1 ∈ s → s ⊆ hu.kernel → s ⊆ L

variable {h : IsConnectedUnipotent U} {H L J M : Subgroup U} {u : U → Base}

theorem LinearEntry.slice (hu : LinearEntry h H u) (hh : Stable h H) :
    ∃ L : Subgroup U, Slice h H L ∧ L ≤ hu.kernel ∧
      ∀ s : Set U, IsPreconnected s → 1 ∈ s → s ⊆ hu.kernel → s ⊆ L := by
  obtain ⟨L,hL,hlt,hm,hl,hs⟩ := hu.reduction hh
  exact ⟨L,⟨hh,hL,hlt.le,(hs (lang_count hL).1).2,u,hu,hl,hm⟩,hl,hm⟩

theorem Stable.one (hh : Stable h H) (hc : countOn (fr h) H = 1) : H = ⊥ := by
  by_contra hn
  obtain ⟨u,hu,_⟩ := entry_exists h hn
  obtain ⟨L,hs,_⟩ := hu.slice hh
  have := hs.count
  omega

theorem Slice.square (s : Slice h H L) (x : U) (hx : x ∈ H) : x*x ∈ L := by
  obtain ⟨u,hu,_,hm⟩ := s.entry
  have hi := s.high.irr.image _ (group_words h (Word.var.mul .var)).continuousOn
  refine hm _ hi.isPreconnected ⟨1,H.one_mem,mul_one _⟩ ?_ ⟨x,hx,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨H.mul_mem hy hy,(hu.add y hy y hy).trans (CharTwo.add_self_eq_zero _)⟩

theorem Stable.descend (hh : Stable h H) (hn : H ≠ ⊥) (hnorm : H.Normal) :
    ∃ L : Subgroup U, Slice h H L ∧ L.Normal ∧ ∀ g : U, ∀ x ∈ H, ⁅g,x⁆ ∈ L := by
  obtain ⟨u,hu,hl,hr⟩ := entry_exists h hn
  obtain ⟨L,s,_,hm⟩ := hu.slice hh
  have hc (g : U) (x : U) (hx : x ∈ H) : ⁅g,x⁆ ∈ L := by
    have hi := hh.irr.image _ (group_words h ((Word.const g).comm .var)).continuousOn
    refine hm _ hi.isPreconnected ⟨1,H.one_mem,commutatorElement_one_right _⟩ ?_ ⟨x,hx,rfl⟩
    rintro _ ⟨y,hy,rfl⟩
    have hg := hnorm.conj_mem y hy g
    have he : u (g*y*g⁻¹) = u y := by
      apply add_right_cancel (b := u g)
      rw [← hl _ hg,inv_mul_cancel_right,hr g y hy,add_comm]
    change ⁅g,y⁆ ∈ hu.kernel
    rw [commutatorElement_def]
    refine ⟨H.mul_mem hg (H.inv_mem hy),?_⟩
    rw [hu.add _ hg _ (H.inv_mem hy),he,← hu.add y hy _ (H.inv_mem hy),
      mul_inv_cancel,hu.zero]
  refine ⟨L,s,?_,hc⟩
  constructor
  intro x hx g
  rw [show g*x*g⁻¹ = ⁅g,x⁆ * x by rw [commutatorElement_def]; group]
  exact L.mul_mem (hc g x (s.le hx)) hx

theorem Slice.fill (s : Slice h H L) (hj : Stable h J)
    {w : U → U} (hw : Word w) (ho : w 1 = 1) (hwH : ∀ x ∈ J, w x ∈ H)
    (hn : ∃ x ∈ J, w x ∉ L) (hl : L ≤ M) (hm : ∀ x ∈ J, w x ∈ M)
    (hd : ∃ o : Set U, IsOpen o ∧ ((H : Set U) ∩ o).Nonempty ∧
      ((H : Set U) ∩ o ⊆ M ∨ (H : Set U) ∩ o ⊆ (M : Set U)ᶜ)) : H ≤ M := by
  have : NoetherianSpace U := group_noetherian
  have reg : RegularWords U := fun {_} t => group_words h t
  obtain ⟨u,hu,hL,hmax⟩ := s.entry
  have hL' : reg.part hu.kernel ≤ L := hmax _ (reg.part_irr _).isPreconnected
    (reg.part _).one_mem (reg.part_le _)
  have hn' : ∃ x ∈ J, u (w x) ≠ 0 := by
    by_contra! hh
    obtain ⟨x,hx,hne⟩ := hn
    exact hne (hmax _ (hj.irr.image _ (reg hw).continuousOn).isPreconnected
      ⟨1,J.one_mem,ho⟩ (image_subset_iff.mpr fun y hy => ⟨hwH y hy,hh y hy⟩) ⟨x,hx,rfl⟩)
  obtain ⟨P,hP⟩ := hu.poly
  obtain ⟨R,hR⟩ := word_polynomial h hw
  let f := fun x => u (w x)
  have hf (x : U) : f x = aeval (entries (mat x)) (bind₁ (entries R) P) := by
    rw [aeval_bind₁]
    change u (w x) = aeval (entries (evaluate (mat x) R)) P
    rw [hR,hP]
  have hr := poly_range h hj.closed (bind₁ (entries R) P)
  rw [← show f = _ from funext hf] at hr
  have hc : (f '' (J : Set U))ᶜ.Finite := by
    rcases hr with ht | ht
    · exfalso
      have h0 : f 1 = 0 := by simp [f,ho,hu.zero]
      have hc' (b : Base) : IsClosed {x | f x = b} := by
        rw [show f = _ from funext hf]
        exact closed_level _ _
      let V := ⋃ a ∈ f '' (J : Set U) \ {0}, {x | f x = a}
      have hv : IsClosed V := ht.sdiff.isClosed_biUnion (fun a _ => hc' a)
      have ht' : (J : Set U) ⊆ {x | f x = 0} ∪ V := by
        intro x hx
        by_cases e : f x = 0
        · exact Or.inl e
        exact Or.inr (mem_iUnion₂.mpr ⟨f x,⟨⟨x,hx,rfl⟩,e⟩,rfl⟩)
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hj.irr _ _ (hc' 0) hv ht' with ht1 | ht1
      · obtain ⟨x,hx,hne⟩ := hn'
        exact hne (ht1 hx)
      obtain ⟨a,ha,ea⟩ := mem_iUnion₂.mp (ht1 J.one_mem)
      exact ha.2 ((show f 1 = a from ea).symm.trans h0)
    exact ht
  have hv (a : Base) : ∃ x ∈ H, x ∈ M ∧ u x = a := by
    obtain ⟨b,_,hb⟩ := infinite_univ.exists_notMem_finite
      (hc.union (hc.image (fun z => a - z)))
    have hb' : b ∈ f '' (J : Set U) := by
      by_contra hh
      exact hb (Or.inl hh)
    have hc' : a - b ∈ f '' (J : Set U) := by
      by_contra hh
      exact hb (Or.inr ⟨a-b,hh,sub_sub_cancel _ _⟩)
    obtain ⟨x,hx,ex⟩ := hb'
    obtain ⟨y,hy,ey⟩ := hc'
    exact ⟨w x*w y,H.mul_mem (hwH x hx) (hwH y hy),M.mul_mem (hm x hx) (hm y hy),
      by rw [hu.add _ (hwH x hx) _ (hwH y hy),show u (w x) = b from ex,
        show u (w y) = _ from ey,add_sub_cancel]⟩
  obtain ⟨S,hs,hsub,hcov⟩ := reg.part_cosets hu.kernel
  apply cosets_fill reg H M s.high.irr S hs (fun _ ha => (hsub ha).1) _ hd
  intro x hx
  obtain ⟨y,hy,hy',he⟩ := hv (u x)
  have hz : x*y⁻¹ ∈ hu.kernel := by
    refine ⟨H.mul_mem hx (H.inv_mem hy),?_⟩
    rw [hu.add _ hx _ (H.inv_mem hy),← he,← hu.add _ hy _ (H.inv_mem hy),
      mul_inv_cancel,hu.zero]
  obtain ⟨a,ha,he'⟩ := hcov _ hz
  refine ⟨a,ha,?_⟩
  simpa [mul_assoc] using M.mul_mem (hl (hL' he')) hy'

end DihedralObstruction

/- Images of products of polynomial words -/

open TopologicalSpace MvPolynomial Set OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance saturationTop : TopologicalSpace U := groupTop U
noncomputable local instance saturationMatTop : TopologicalSpace (Mat Base n) := zariskiMatrix Base n

variable {h : IsConnectedUnipotent U} {H L J M : Subgroup U}

theorem Slice.fill_closed (s : Slice h H L) (hj : Stable h J)
    {w : U → U} (hw : Word w) (ho : w 1 = 1) (hwH : ∀ x ∈ J, w x ∈ H)
    (hn : ∃ x ∈ J, w x ∉ L) (hl : L ≤ M) (hm : ∀ x ∈ J, w x ∈ M)
    (hc : IsClosed (M : Set U)) : H ≤ M := by
  apply s.fill hj hw ho hwH hn hl hm
  by_cases he : H ≤ M
  · exact ⟨univ,isOpen_univ,⟨1,H.one_mem,mem_univ _⟩,Or.inl fun _ hx => he hx.1⟩
  obtain ⟨x,hx,hne⟩ := Set.not_subset.mp (show ¬(H : Set U) ⊆ M from he)
  exact ⟨_,hc.isOpen_compl,⟨x,hx,hne⟩,Or.inr inter_subset_right⟩

theorem point_subst {σ : Type} (P : Mat (MvPolynomial σ Base) n) (a : σ → Base) :
    PrimeSpectrum.comap (bind₁ (entries P)).toRingHom (pointToPoint a) =
      point ((aeval a).mapMatrix P) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro p
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change bind₁ (entries P) p ∈ (vanishingIdeal Base {a} : Ideal (MvPolynomial σ Base)) ↔
    p ∈ (vanishingIdeal Base {entries ((aeval a).mapMatrix P)} : Ideal (Pol Base n))
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff, aeval_bind₁]
  rfl

set_option maxHeartbeats 800000 in
theorem Slice.fill_product (s : Slice h H L) (hj : Stable h J)
    {w : U → U} (hw : Word w) (ho : w 1 = 1) (hwH : ∀ x ∈ J, w x ∈ H)
    (hn : ∃ x ∈ J, w x ∉ L) (hl : L ≤ M) (hm : ∀ x ∈ J, w x ∈ M)
    (hp : ∀ y ∈ M, ∃ x ∈ J, ∃ z ∈ L, y = w x * z) : H ≤ M := by
  apply s.fill hj hw ho hwH hn hl hm
  obtain ⟨R,hR⟩ := word_polynomial h hw
  obtain ⟨S,hS⟩ := mat_closed_iff.mp (mat_image_closed h hj.closed)
  obtain ⟨T,hT⟩ := mat_closed_iff.mp (mat_image_closed h s.low.closed)
  let I := Fin n × Fin n
  let l : I → I ⊕ I := Sum.inl
  let r : I → I ⊕ I := Sum.inr
  let V : Set (MvPolynomial (I ⊕ I) Base) := rename l '' S ∪ rename r '' T
  let A (b : I → Base) : Mat Base n := Matrix.of fun i j => b (i,j)
  let P : Mat (MvPolynomial (I ⊕ I) Base) n :=
    R.map (rename l) * Matrix.of (fun i j => X (r (i,j)))
  have evalP (b : I ⊕ I → Base) :
      (aeval b).mapMatrix P = evaluate (A (b ∘ l)) R * A (b ∘ r) := by
    unfold P
    rw [map_mul]
    congr 1
    · exact Matrix.ext fun i j => aeval_rename l b (R i j)
    · exact Matrix.ext fun i j => aeval_X b (r (i,j))
  have zeros (b : I ⊕ I → Base) : (∀ p ∈ V, aeval b p = 0) ↔
      A (b ∘ l) ∈ mat '' (J : Set U) ∧ A (b ∘ r) ∈ mat '' (L : Set U) := by
    rw [hS,hT]
    simp only [V, Set.mem_union, or_imp, forall_and, Set.forall_mem_image, aeval_rename]
    rfl
  obtain ⟨W,hW,hw'⟩ := image_on_points V (bind₁ (entries P))
  have eq : (M : Set U) = (point ∘ mat) ⁻¹' W := by
    ext y
    have hmax : (point (mat y)).asIdeal.IsMaximal :=
      inferInstanceAs (vanishingIdeal Base {entries (mat y)} : Ideal (Pol Base n)).IsMaximal
    rw [mem_preimage,Function.comp_apply,hw' _ hmax]
    constructor
    · intro hy
      obtain ⟨x,hx,z,hz,rfl⟩ := hp y hy
      let b := Sum.elim (entries (mat x)) (entries (mat z))
      refine ⟨b,(zeros b).mpr ⟨⟨x,hx,rfl⟩,⟨z,hz,rfl⟩⟩,?_⟩
      rw [point_subst,evalP]
      change point (evaluate (mat x) R * mat z) = _
      rw [hR]
      rfl
    · rintro ⟨b,hb,eb⟩
      obtain ⟨⟨x,hx,ex⟩,⟨z,hz,ez⟩⟩ := (zeros b).mp hb
      rw [point_subst,evalP,← ex,← ez,hR] at eb
      have e : w x * z = y := mat_inj (point_inj eb)
      rw [← e]
      exact M.mul_mem (hm x hx) (hl hz)
  rw [eq]
  exact dichotomy s.high.irr ⟨1,H.one_mem⟩
    (inducing_point.continuous.comp inducing_mat.continuous) hW

end DihedralObstruction

/- Commutators modulo a central subgroup -/

open Set OMA.S_mo_69397
open scoped commutatorElement

namespace DihedralObstruction

section
variable {G : Type} [Group G]

theorem qcomm (C : Subgroup G) [C.Normal] (x y : G) :
    Commute (QuotientGroup.mk' C x) (QuotientGroup.mk' C y) ↔ ⁅x,y⁆ ∈ C := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact QuotientGroup.eq_one_iff _

def modCenter (C : Subgroup G) [C.Normal] (S : Set G) : Subgroup G :=
  (Subgroup.centralizer (QuotientGroup.mk' C '' S)).comap (QuotientGroup.mk' C)

theorem mem_modCenter {C : Subgroup G} [C.Normal] {S : Set G} {x : G} :
    x ∈ modCenter C S ↔ ∀ y ∈ S, ⁅y,x⁆ ∈ C := by
  rw [modCenter,Subgroup.mem_comap,Subgroup.mem_centralizer_iff,forall_mem_image]
  exact forall_congr' fun y => forall_congr' fun _ => qcomm C y x

theorem comm_hom_mod (C : Subgroup G) [C.Normal] (J : Subgroup G) (g : G)
    (hc : ∀ x ∈ J, ∀ y ∈ J, ⁅x,⁅g,y⁆⁆ ∈ C) :
    ∃ f : J →* G ⧸ C, ∀ x : J, f x = QuotientGroup.mk' C ⁅g,x.val⁆ := by
  let q := QuotientGroup.mk' C
  refine ⟨{ toFun := fun x => q ⁅g,x.val⁆
            map_one' := by simp
            map_mul' := ?_ }, fun _ => rfl⟩
  intro x y
  have he := ((qcomm C _ _).mpr (hc _ x.property _ y.property)).eq
  change q ⁅g,x.val * y.val⁆ = q ⁅g,x.val⁆ * q ⁅g,y.val⁆
  rw [commutatorElement_mul_right_eq_mul_conj,map_mul,map_inv,map_mul,map_mul,
    mul_assoc (q ⁅g,x.val⁆), he, ← mul_assoc,mul_inv_cancel_right]

end

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance flagToolsTop : TopologicalSpace U := groupTop U

variable {h : IsConnectedUnipotent U} {J N C : Subgroup U}

theorem closed_modCenter (h : IsConnectedUnipotent U) (hc : IsClosed (C : Set U))
    [C.Normal] (S : Set U) : IsClosed (modCenter C S : Set U) := by
  have he : (modCenter C S : Set U) =
      ⋂ y ∈ S, (fun x => ⁅y,x⁆) ⁻¹' (C : Set U) := by
    ext x
    rw [mem_iInter₂]
    exact mem_modCenter
  rw [he]
  exact isClosed_biInter fun y _ => hc.preimage (group_words h ((Word.const y).comm .var))

theorem Slice.cover (s : Slice h N C) [C.Normal] (hj : Stable h J)
    (g : U) (hh : ∀ x ∈ J, ⁅g,x⁆ ∈ N) (hc : ∀ x ∈ J, ∀ y ∈ N, ⁅x,y⁆ ∈ C)
    (hn : ∃ x ∈ J, ⁅g,x⁆ ∉ C) :
    ∀ y ∈ N, ∃ x ∈ J, ∃ c ∈ C, y = ⁅g,x⁆ * c := by
  obtain ⟨f,hf⟩ := comm_hom_mod C J g (fun x hx y hy => hc x hx _ (hh _ hy))
  let q := QuotientGroup.mk' C
  let M := f.range.comap q
  have hl : C ≤ M := fun x hx => show q x ∈ f.range by
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact f.range.one_mem
  have hm : ∀ x ∈ J, ⁅g,x⁆ ∈ M := fun x hx => ⟨⟨x,hx⟩,hf _⟩
  have hp : ∀ y ∈ M, ∃ x ∈ J, ∃ c ∈ C, y = ⁅g,x⁆ * c := by
    intro y hy
    obtain ⟨x,hx⟩ := (show ∃ x, f x = q y from hy)
    rw [hf] at hx
    exact ⟨x,x.property,_,QuotientGroup.eq.mp hx,(mul_inv_cancel_left _ _).symm⟩
  have he := s.fill_product hj ((Word.const g).comm .var) (commutatorElement_one_right _)
    hh hn hl hm hp
  exact fun y hy => hp y (he hy)

theorem closed_all (S : Set U) (p : U → U → Prop)
    (hc : ∀ y ∈ S, IsClosed {x | p y x}) : IsClosed {x | ∀ y ∈ S, p y x} := by
  convert isClosed_biInter (f := fun y => {x | p y x}) hc using 1
  ext
  simp

theorem flag_irreducible (h : IsConnectedUnipotent U) (C N K : Subgroup U)
    (hc : IsClosed (C : Set U))
    (hd : ∀ g : U, (∀ k ∈ K, ⁅g,k⁆ ∈ C) ∨ (∀ x ∈ N, g * x * g⁻¹ = x⁻¹)) :
    (∀ g : U, ∀ k ∈ K, ⁅g,k⁆ ∈ C) ∨ (∀ g : U, ∀ x ∈ N, g * x * g⁻¹ = x⁻¹) := by
  have : TopologicalSpace.NoetherianSpace U := group_noetherian
  have : T1Space U := group_t1
  have hw : RegularWords U := fun {_} w => group_words h w
  have ha := closed_all (K : Set U) (fun k g => ⁅g,k⁆ ∈ C)
    (fun k _ => hc.preimage (hw (Word.var.comm (.const k))))
  have hb := closed_all (N : Set U) (fun x g => g * x * g⁻¹ = x⁻¹)
    (fun x _ => (isClosed_singleton (x := x⁻¹)).preimage
      (hw ((Word.var.mul (.const x)).mul Word.var.inv)))
  have hi := hw.irreducible (group_connected h)
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp hi _ _ ha hb (fun g _ => hd g)).imp
    (fun h₁ g => h₁ (mem_univ g)) (fun h₂ g => h₂ (mem_univ g))

end DihedralObstruction

/- Assembly of the flag from the successive subgroups -/

open Set OMA.S_mo_69397 DihedralGroup
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance constructionTop : TopologicalSpace U := groupTop U
variable {h : IsConnectedUnipotent U} {K N C : Subgroup U}

theorem topStable (h : IsConnectedUnipotent U) : Stable h ⊤ := by
  have : TopologicalSpace.NoetherianSpace U := group_noetherian
  have hw : RegularWords U := fun {_} w => group_words h w
  exact ⟨isClosed_univ,hw.irreducible (group_connected h),fun _ _ => Subgroup.mem_top _⟩

theorem Slice.involutions (s : Slice h C ⊥) (x : U) (hx : x ∈ C) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (Subgroup.mem_bot.mp (s.square x hx))

theorem Slice.norm_family (s : Slice h N C) (sc : Slice h C ⊥)
    (hk : Stable h K) (ha : ∀ x ∈ N, ∀ y ∈ N, Commute x y)
    (ht : ∃ x ∈ N, x⁻¹ ≠ x) (g : U)
    (hp : ∀ k ∈ K, g * k * g⁻¹ * k ∈ N ∧ (g * k * g⁻¹ * k) * (g * k * g⁻¹ * k) = 1) :
    ∀ k ∈ K, g * k * g⁻¹ * k ∈ C := by
  have : T1Space U := group_t1
  let M : Subgroup U :=
    { carrier := {x | x ∈ N ∧ x*x = 1}
      one_mem' := ⟨N.one_mem,one_mul _⟩
      mul_mem' := by
        intro x y hx hy
        refine ⟨N.mul_mem hx.1 hy.1,?_⟩
        rw [mul_assoc, ← mul_assoc y, (ha y hy.1 x hx.1).eq, mul_assoc x y y,
          hy.2,mul_one,hx.2]
      inv_mem' := by
        intro x hx
        rw [inv_eq_of_mul_eq_one_right hx.2]
        exact hx }
  by_contra! hn
  have hc : IsClosed (M : Set U) := s.high.closed.inter
    (isClosed_singleton.preimage (group_words h (Word.var.mul .var)))
  have hl : C ≤ M := fun x hx => ⟨s.le hx,by
    exact (congrArg (fun y => y*x) (sc.involutions x hx).symm).trans (inv_mul_cancel _)⟩
  have he := s.fill_closed hk ((((Word.const g).mul .var).mul (.const g⁻¹)).mul .var)
    (by simp) (fun x hx => (hp x hx).1) hn hl hp hc
  obtain ⟨x,hx,hne⟩ := ht
  exact hne (inv_eq_of_mul_eq_one_right (he hx).2)

theorem assemble [C.Normal] (sk : Slice h ⊤ K) (sn : Slice h K N) (sc : Slice h N C)
    (sb : Slice h C ⊥) (hc : ∀ x ∈ C, ∀ g : U, Commute g x)
    (hkn : ∀ k ∈ K, ∀ x ∈ N, Commute k x)
    (hn : ∀ g : U, ∀ x ∈ N, ⁅g,x⁆ ∈ C)
    (hk : ∀ g : U, ∀ x ∈ K, ⁅g,x⁆ ∈ N)
    (hg : ∀ g x : U, ⁅g,x⁆ ∈ K)
    (ht : ∃ x ∈ N, x⁻¹ ≠ x) (r : U) (hr : r ∈ K) :
    ∃ F : Flag U, r ∈ F.K := by
  have : T1Space U := group_t1
  have hub : IsClosed ((⊥ : Subgroup U) : Set U) := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  refine ⟨{ C := C
            N := N
            K := K
            cn := sc.le
            nk := sn.le
            central := hc
            kn := hkn
            stepN := hn
            stepK := hk
            stepG := hg
            squareG := fun g => sk.square g (Subgroup.mem_top _)
            squareK := sn.square
            invC := sb.involutions
            squareN := sc.square
            norm := fun g _ _ => sc.norm_family sb sk.low (fun x hx => hkn x (sn.le hx)) ht g
            centers := ?_
            squares := ?_
            coverN := fun g => sc.cover sk.low g (hk g) (fun x _ => hn x)
            irreducible := flag_irreducible h C N K sc.low.closed },hr⟩
  · intro g he
    by_cases hne : ∃ x : U, ⁅g,x⁆ ∉ N
    · right
      have hM : N ≤ modCenter ⊥ (K : Set U) := fun x hx =>
        mem_modCenter.mpr fun k hK => commutatorElement_eq_one_iff_commute.mpr (hkn k hK x hx)
      have hm : ∀ x : U, ⁅g,x⁆ ∈ modCenter ⊥ (K : Set U) := fun x =>
        mem_modCenter.mpr fun k hK => commutatorElement_eq_one_iff_commute.mpr (he x k hK).symm
      have hle := sn.fill_closed sk.high ((Word.const g).comm .var) (commutatorElement_one_right _)
        (fun x _ => hg g x) (by obtain ⟨x,hx⟩ := hne; exact ⟨x,Subgroup.mem_top _,hx⟩)
        hM (fun x _ => hm x) (closed_modCenter h hub _)
      exact fun x hx y hy => commutatorElement_eq_one_iff_commute.mp (mem_modCenter.mp (hle hy) x hx)
    exact Or.inl fun x => Classical.byContradiction fun hn' => hne ⟨x,hn'⟩
  · intro g he hne x
    by_contra hx
    have hM : N ≤ modCenter C {g} := fun y hy => mem_modCenter.mpr (by
      rintro _ rfl; exact hn _ y hy)
    have hle := sn.fill_closed sk.high (Word.var.mul .var) (one_mul _)
      (fun y hy => sk.square y hy) ⟨x,Subgroup.mem_top _,hx⟩ hM
      (fun y _ => mem_modCenter.mpr (by rintro _ rfl; exact he y)) (closed_modCenter h sc.low.closed _)
    obtain ⟨k,hk',hn'⟩ := hne
    exact hn' (mem_modCenter.mp (hle hk') _ rfl)

end DihedralObstruction

/- The rotation and its square in the rational point group -/

open OMA.S_mo_69397 DihedralGroup
open scoped commutatorElement

namespace DihedralObstruction

abbrev D := DihedralGroup 8

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance rotTop : TopologicalSpace U := groupTop U

structure Points (h : IsConnectedUnipotent U) (d : D →* U) : Prop where
  inj : Function.Injective d
  fixed : d.range = fixedSub (fr h)

variable {h : IsConnectedUnipotent U} {d : D →* U}

namespace Points

theorem card (p : Points h d) (H : Subgroup U) :
    Nat.card (H.comap d) = countOn (fr h) H := by
  rw [Nat.card_congr ((H.comap d).equivMapOfInjective d p.inj).toEquiv,
    Subgroup.map_comap_eq,p.fixed]
  rfl

theorem total (p : Points h d) : countOn (fr h) ⊤ = 16 := by
  rw [← p.card,Subgroup.comap_top,Subgroup.card_top,DihedralGroup.nat_card]

theorem fixed_point (p : Points h d) (x : D) : fr h (d x) = d x := by
  change d x ∈ fixedSub (fr h)
  rw [← p.fixed]
  exact ⟨x,rfl⟩

theorem index (p : Points h d) {K : Subgroup U} (s : Slice h ⊤ K) :
    (K.comap d).index = 2 := by
  have ht := s.count
  rw [p.total,← p.card] at ht
  have hc := (K.comap d).index_mul_card
  rw [show Nat.card (K.comap d) = 8 by omega,DihedralGroup.nat_card] at hc
  omega

theorem alternatives (p : Points h d) {K : Subgroup U} (s : Slice h ⊤ K) :
    d (r 1) ∈ K ∨ d (sr 0) ∈ K ∨ d (sr 1) ∈ K := by
  by_cases hr : d (r 1) ∈ K
  · exact Or.inl hr
  by_cases hs : d (sr 0) ∈ K
  · exact Or.inr (Or.inl hs)
  right; right
  change sr 1 ∈ K.comap d
  rw [show (sr 1 : D) = sr 0 * r 1 by decide,Subgroup.mul_mem_iff_of_index_two (p.index s)]
  exact iff_of_false hs hr

theorem rotation (p : Points h d) {K N : Subgroup U} (s : Slice h ⊤ K)
    (hkn : ∀ x ∈ K, ∀ y ∈ N, Commute x y) (hr : d (r 2) ∈ N) : d (r 1) ∈ K := by
  have hno (i : ZMod 8) (hi : ¬ Commute (sr i) (r 2)) (hk : d (sr i) ∈ K) : False := by
    apply hi
    apply p.inj
    rw [map_mul,map_mul]
    exact (hkn _ hk _ hr).eq
  rcases p.alternatives s with hk | hk | hk
  · exact hk
  · exact (hno 0 (by change (sr 0 : D) * r 2 ≠ r 2 * sr 0; decide) hk).elim
  · exact (hno 1 (by change (sr 1 : D) * r 2 ≠ r 2 * sr 1; decide) hk).elim

theorem second (p : Points h d) {K N : Subgroup U} (s : Slice h ⊤ K)
    (hk : ∀ g : U, ∀ x ∈ K, ⁅g,x⁆ ∈ N) :
    d (r 2) ∈ N ∧ ∃ g : U, ∃ x ∈ K, ⁅g,x⁆ = d (r 2) ∨ ⁅g,x⁆ = (d (r 2))⁻¹ := by
  have he : ∃ g : U, ∃ x ∈ K, ⁅g,x⁆ = d (r 2) ∨ ⁅g,x⁆ = (d (r 2))⁻¹ := by
    rcases p.alternatives s with hx | hx | hx
    · exact ⟨d (sr 0),_,hx,Or.inr (by rw [← map_commutatorElement,← map_inv]; congr 1)⟩
    · exact ⟨d (r 1),_,hx,Or.inl (by rw [← map_commutatorElement]; congr 1)⟩
    · exact ⟨d (r 1),_,hx,Or.inl (by rw [← map_commutatorElement]; congr 1)⟩
  refine ⟨?_,he⟩
  obtain ⟨g,x,hx,he⟩ := he
  have hm := hk g x hx
  rcases he with he | he
  · rwa [he] at hm
  · rwa [he,N.inv_mem_iff] at hm

theorem noninv (p : Points h d) : (d (r 2))⁻¹ ≠ d (r 2) := by
  rw [← map_inv]
  exact fun he => (by decide : (r 2 : D)⁻¹ ≠ r 2) (p.inj he)

end Points

theorem points_of_equiv (h : IsConnectedUnipotent U) (e : D ≃* U.comap (extend n)) :
    Points h (((extend n).subgroupComap U).comp e.toMonoidHom) := by
  constructor
  · intro x y he
    apply e.injective
    apply Subtype.ext
    exact extendInjective n (congrArg Subtype.val he)
  ext x
  change (∃ y : D, (extend n).subgroupComap U (e y) = x) ↔ fr h x = x
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => ⟨e y,hy⟩,fun ⟨y,hy⟩ => ⟨e.symm y,by rw [e.apply_symm_apply,hy]⟩⟩

end DihedralObstruction

/- The two cases for the derived group -/

open Set OMA.S_mo_69397 DihedralGroup
open scoped commutatorElement

namespace DihedralObstruction

section

variable {G : Type} [Group G] {N C : Subgroup G}

theorem central_conj (hc : ∀ c ∈ C, ∀ g : G, Commute g c)
    (x y c : G) (hx : c ∈ C) :
    x * (c * y) * x⁻¹ = c * (x * y * x⁻¹) := by
  rw [← mul_assoc, (hc c hx x).eq]
  group

theorem derived_central (hc : ∀ c ∈ C, ∀ g : G, Commute g c)
    (hn : ∀ g : G, ∀ x ∈ N, ⁅g,x⁆ ∈ C) [N.Normal]
    (a b : G) (x : G) (hx : x ∈ N) : Commute x ⁅a,b⁆ := by
  have act (g k z : G) (hz : z ∈ N) :
      g * (k * z * k⁻¹) * g⁻¹ = ⁅k,z⁆ * (⁅g,z⁆ * z) := by
    rw [show k * z * k⁻¹ = ⁅k,z⁆ * z by rw [commutatorElement_def]; group,
        central_conj hc _ _ _ (hn k z hz)]
    simp only [commutatorElement_def]
    group
  let y := (b*a)⁻¹ * x * (b*a)⁻¹⁻¹
  have hy : y ∈ N := Subgroup.Normal.conj_mem inferInstance _ hx _
  have he : a * (b * y * b⁻¹) * a⁻¹ = b * (a * y * a⁻¹) * b⁻¹ := by
    rw [act a b y hy,act b a y hy,← mul_assoc,(hc _ (hn a y hy) ⁅b,y⁆).eq,mul_assoc]
  symm
  change ⁅a,b⁆ * x = x * ⁅a,b⁆
  calc
    _ = a * (b * y * b⁻¹) * a⁻¹ * ⁅a,b⁆ := by dsimp [y,commutatorElement_def]; group
    _ = _ := by rw [he]; dsimp [y,commutatorElement_def]; group

end

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance centralizerTop : TopologicalSpace U := groupTop U
variable {h : IsConnectedUnipotent U} {K N C : Subgroup U}

theorem Slice.centralize (s : Slice h K N) (hj : Stable h (⊤ : Subgroup U))
    (B : Subgroup U) (hl : ∀ y ∈ N, ∀ z ∈ B, Commute z y)
    {w : U → U} (hw : Word w) (ho : w 1 = 1) (hk : ∀ x, w x ∈ K)
    (hn : ∃ x, w x ∉ N) (hc : ∀ x, ∀ z ∈ B, Commute z (w x)) :
    ∀ y ∈ K, ∀ z ∈ B, Commute y z := by
  have : T1Space U := group_t1
  have hub : IsClosed ((⊥ : Subgroup U) : Set U) := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  have he := s.fill_closed hj hw ho (fun x _ => hk x)
    (by obtain ⟨x,hx⟩ := hn; exact ⟨x,Subgroup.mem_top _,hx⟩)
    (M := modCenter ⊥ (B : Set U))
    (fun y hy => mem_modCenter.mpr fun z hz => commutatorElement_eq_one_iff_commute.mpr
      (hl y hy z hz))
    (fun x _ => mem_modCenter.mpr fun z hz => commutatorElement_eq_one_iff_commute.mpr
      (hc x z hz)) (closed_modCenter h hub _)
  exact fun y hy z hz =>
    (commutatorElement_eq_one_iff_commute.mp (mem_modCenter.mp (he hy) z hz)).symm

theorem central_cases [C.Normal] [N.Normal]
    (sn : Slice h K N) (sc : Slice h N C)
    (hc : ∀ x ∈ C, ∀ g : U, Commute g x)
    (hn : ∀ g : U, ∀ x ∈ N, ⁅g,x⁆ ∈ C)
    (hk : ∀ g : U, ∀ x ∈ K, ⁅g,x⁆ ∈ N)
    (hg : ∀ g x : U, ⁅g,x⁆ ∈ K)
    (ht : ∃ g : U, ∃ x ∈ K, ⁅g,x⁆ ∉ C) :
    (∀ k ∈ K, ∀ x ∈ N, Commute k x) ∨
    ((∀ g x : U, ⁅g,x⁆ ∈ N) ∧ (∀ y ∈ N, ∀ x ∈ N, Commute y x)) := by
  have hd := derived_central hc hn
  have hj := topStable h
  obtain ⟨g,k,hk',he⟩ := ht
  by_cases hm : ∀ a b : U, ⁅a,b⁆ ∈ N
  · refine Or.inr ⟨hm,?_⟩
    exact sc.centralize hj N (fun y hy z _ => hc y hy z) ((Word.const g).comm .var)
      (commutatorElement_one_right _) (hm g) ⟨k,he⟩ (hd g)
  left
  push Not at hm
  obtain ⟨a,b,hab⟩ := hm
  have hna : ∀ y ∈ N, ∀ z ∈ N, Commute z y := by
    by_cases h2 : ∃ x y : U, ⁅g,⁅x,y⁆⁆ ∉ C
    · obtain ⟨x,y,hxy⟩ := h2
      have ha := sc.centralize hj N (fun t ht z _ => hc t ht z)
        ((Word.const g).comm ((Word.const x).comm .var)) (by simp)
        (fun z => hk g _ (hg x z)) ⟨y,hxy⟩ (fun z => hd g ⁅x,z⁆)
      exact fun t ht z hz => ha z hz t ht
    exfalso
    push Not at h2
    have hle := sn.fill_closed hj ((Word.const a).comm .var) (commutatorElement_one_right _)
      (fun x _ => hg a x) ⟨b,Subgroup.mem_top _,hab⟩ (M := modCenter C {g})
      (fun x hx => mem_modCenter.mpr (by rintro _ rfl; exact hn _ x hx))
      (fun x _ => mem_modCenter.mpr (by rintro _ rfl; exact h2 a x))
      (closed_modCenter h sc.low.closed _)
    exact he (mem_modCenter.mp (hle hk') _ rfl)
  exact sn.centralize hj N hna ((Word.const a).comm .var) (commutatorElement_one_right _)
    (hg a) ⟨b,hab⟩ (hd a)

end DihedralObstruction

/- Replacing the subgroup with eight rational points -/

open Set OMA.S_mo_69397 DihedralGroup
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance exchangeTop : TopologicalSpace U := groupTop U

variable {h : IsConnectedUnipotent U} {K N C J : Subgroup U}

theorem Slice.intermediate (s : Slice h K N) (hj : Stable h J)
    (hn : N ≤ J) (hk : J ≤ K) : J = N ∨ J = K := by
  by_cases he : J ≤ N
  · exact Or.inl (he.antisymm hn)
  obtain ⟨x,hx,hne⟩ := Set.not_subset.mp (show ¬(J : Set U) ⊆ N from he)
  exact Or.inr (hk.antisymm (s.fill_closed hj Word.var rfl (fun _ hh => hk hh)
    ⟨x,hx,hne⟩ hn (fun _ hh => hh) hj.closed))

theorem Slice.exchange (sk : Slice h ⊤ K) (sn : Slice h K N) (sj : Slice h ⊤ J)
    (hn : N ≤ J) (ht : countOn (fr h) ⊤ = 16) : Slice h J N := by
  have hk := sk.count
  have hj := sj.count
  have hc := sn.count
  by_cases he : J ≤ K
  · rcases sn.intermediate sj.low hn he with e | e
    · rw [e] at hj
      omega
    rwa [e]
  obtain ⟨u,hu,hk',hm⟩ := sk.entry
  have hnj : ∃ x ∈ J, u x ≠ 0 := by
    by_contra! h0
    exact he (hm _ sj.low.irr.isPreconnected J.one_mem
      (fun x hx => ⟨Subgroup.mem_top _,h0 x hx⟩))
  have hu' : LinearEntry h J u := ⟨hu.poly,
    fun x _ y _ => hu.add x (Subgroup.mem_top _) y (Subgroup.mem_top _),hnj,
    fun x _ => hu.frob x (Subgroup.mem_top _)⟩
  obtain ⟨B,sb,hb,hm'⟩ := hu'.slice sj.low
  have hB : B ≤ K := hm _ sb.low.irr.isPreconnected B.one_mem
    fun _ hx => ⟨Subgroup.mem_top _,(hb hx).2⟩
  have hN : N ≤ B := hm' _ sn.low.irr.isPreconnected N.one_mem
    fun _ hx => ⟨hn hx,(hk' (sn.le hx)).2⟩
  rcases sn.intermediate sb.low hN hB with e | e
  · rwa [← e]
  have hc' := sb.count
  rw [e] at hc'
  omega

theorem rotation_central [C.Normal] {d : D →* U} (p : Points h d) (sc : Slice h N C)
    (sb : Slice h C ⊥) (hc : ∀ x ∈ C, ∀ g : U, Commute g x)
    (hn : ∀ g : U, ∀ x ∈ N, ⁅g,x⁆ ∈ C) (hm : ∀ g x : U, ⁅g,x⁆ ∈ N) :
    ∀ x ∈ N, Commute (d (r 1)) x := by
  have hi (t : U) (ht : t*t = 1) (he : ⁅t,d (r 1)⁆ = (d (r 2))⁻¹) :
      ∀ x ∈ N, t*x*t⁻¹ = x⁻¹ := by
    have hne : ⁅t,d (r 1)⁆ ∉ C := by
      rw [he,C.inv_mem_iff]
      exact fun hh => p.noninv (sb.involutions _ hh)
    intro x hx
    obtain ⟨k,_,c,hc',rfl⟩ := sc.cover (topStable h) t (fun y _ => hm t y)
      (fun y _ => hn y) ⟨d (r 1),Subgroup.mem_top _,hne⟩ x hx
    have he' : t*c*t⁻¹ = c := by rw [(hc c hc' t).eq]; group
    have hh : Commute (t*t) k := by rw [ht]; exact Commute.one_left _
    rw [show t * (⁅t,k⁆ * c) * t⁻¹ = (t * ⁅t,k⁆ * t⁻¹) * (t*c*t⁻¹) by group,
      Flag.invertComm hh,he',mul_inv_rev,sb.involutions _ hc',(hc c hc' _).eq]
  have hi' (i : ZMod 8) (he : ⁅sr i,r 1⁆ = (r 2 : D)⁻¹) :=
    hi (d (sr i)) (by rw [← map_mul,sr_mul_self,map_one])
      (by rw [← map_commutatorElement,he,map_inv])
  intro x hx
  have a := hi' 0 (by decide) x⁻¹ (N.inv_mem hx)
  have b := hi' 1 (by decide) x hx
  have he : d (r 1) * x * (d (r 1))⁻¹ = x := by
    rw [show d (r 1) = d (sr 0) * d (sr 1) by rw [← map_mul]; congr 1]
    calc
      _ = d (sr 0) * (d (sr 1) * x * (d (sr 1))⁻¹) * (d (sr 0))⁻¹ := by group
      _ = x := by rw [b,a,inv_inv]
  exact mul_inv_eq_iff_eq_mul.mp he

end DihedralObstruction

/- The kernel of the rotation commutator modulo the center -/

open Set OMA.S_mo_69397 DihedralGroup MvPolynomial
open scoped commutatorElement

namespace DihedralObstruction

section
variable {G : Type} [Group G] {N C : Subgroup G}

theorem comm_conjugate_fix (hc : ∀ x ∈ C, ∀ g : G, Commute g x)
    (hm : ∀ g x : G, ⁅g,x⁆ ∈ N) (ha : ∀ y ∈ N, ∀ x ∈ N, Commute y x)
    (r : G) (hr : ∀ x ∈ N, Commute r x) (k : G) (hk : ⁅r,k⁆ ∈ C) (x : G) :
    Commute ⁅r,x⁆ k := by
  let z := ⁅k,r⁆
  let y := ⁅k,x⁆
  have hz : z ∈ C := by
    rw [show z = ⁅r,k⁆⁻¹ by simp only [z,commutatorElement_def]; group]
    exact C.inv_mem hk
  have he : ⁅z*r,y*x⁆ = ⁅r,x⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_commute.mpr (hc z hz _).symm,
        mul_one,(hc z hz _).symm.eq,mul_inv_cancel_right,
        commutatorElement_mul_right_eq_mul_conj,
        commutatorElement_eq_one_iff_commute.mpr (hr y (hm k x)),one_mul,
        (ha y (hm k x) _ (hm r x)).eq,mul_inv_cancel_right]
  have h1 : k * ⁅r,x⁆ * k⁻¹ = ⁅z*r,y*x⁆ := by
    simp only [z,y,commutatorElement_def]
    group
  exact (show Commute k ⁅r,x⁆ from mul_inv_eq_iff_eq_mul.mp (h1.trans he)).symm
end

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance secondTop : TopologicalSpace U := groupTop U
variable {h : IsConnectedUnipotent U} {K N C : Subgroup U}

theorem replace_level [C.Normal] (sk : Slice h ⊤ K) (sn : Slice h K N) (sc : Slice h N C)
    (hc : ∀ x ∈ C, ∀ g : U, Commute g x)
    (hn : ∀ g : U, ∀ x ∈ N, ⁅g,x⁆ ∈ C)
    (hm : ∀ g x : U, ⁅g,x⁆ ∈ N)
    (ha : ∀ y ∈ N, ∀ x ∈ N, Commute y x)
    (r : U) (hr : ∀ x ∈ N, Commute r x) (hf : fr h r = r)
    (ht : ∃ x : U, ⁅r,x⁆ ∉ C) (htot : countOn (fr h) ⊤ = 16) :
    ∃ J : Subgroup U, Slice h ⊤ J ∧ Slice h J N ∧ ∀ k ∈ J, ∀ x ∈ N, Commute k x := by
  obtain ⟨u,hu,hl,hmax⟩ := sc.entry
  have hw := (Word.const r).comm (Word.var (G := U))
  let v := fun x => u ⁅r,x⁆
  have hv : LinearEntry h ⊤ v := by
    constructor
    · obtain ⟨P,hP⟩ := hu.poly
      obtain ⟨R,hR⟩ := word_polynomial h hw
      refine ⟨bind₁ (entries R) P,fun x => ?_⟩
      rw [aeval_bind₁]
      change u ⁅r,x⁆ = aeval (entries (evaluate (mat x) R)) P
      rw [hR,hP]
      rfl
    · intro x _ y _
      have h1 := hn x _ (hm r y)
      have h2 := sc.le h1
      change u ⁅r,x*y⁆ = _
      rw [show ⁅r,x*y⁆ = ⁅r,x⁆ * (⁅x,⁅r,y⁆⁆ * ⁅r,y⁆) by
        simp only [commutatorElement_def]; group,
        hu.add _ (hm r x) _ (N.mul_mem h2 (hm r y)),
        hu.add _ h2 _ (hm r y), (hl h1).2,zero_add]
    · by_contra! he
      obtain ⟨x,hx⟩ := ht
      have hi := sk.high.irr.image _ (group_words h hw).continuousOn
      exact hx (hmax _ hi.isPreconnected ⟨1,Subgroup.mem_top _,commutatorElement_one_right _⟩
        (image_subset_iff.mpr fun y hy => ⟨hm r y,he y hy⟩) ⟨x,Subgroup.mem_top _,rfl⟩)
    · intro x _
      change u ⁅r,fr h x⁆ = _
      rw [← show fr h ⁅r,x⁆ = ⁅r,fr h x⁆ by rw [map_commutatorElement,hf],hu.frob _ (hm r x)]
  obtain ⟨J,sj,hj,hmax'⟩ := hv.slice sk.high
  have hjn : N ≤ J := by
    apply hmax' _ sc.high.irr.isPreconnected N.one_mem
    intro x hx
    exact ⟨Subgroup.mem_top _,show u ⁅r,x⁆ = 0 by
      rw [commutatorElement_eq_one_iff_commute.mpr (hr x hx),hu.zero]⟩
  have hrc : ∀ k ∈ J, ⁅r,k⁆ ∈ C := by
    have hi := sj.low.irr.image _ (group_words h hw).continuousOn
    exact fun k hk => hmax _ hi.isPreconnected ⟨1,J.one_mem,commutatorElement_one_right _⟩
      (image_subset_iff.mpr fun y hy => ⟨hm r y,(hj hy).2⟩) ⟨k,hk,rfl⟩
  refine ⟨J,sj,sk.exchange sn sj hjn htot,?_⟩
  intro k hk x hx
  obtain ⟨y,_,z,hz,rfl⟩ := sc.cover sk.high r (fun t _ => hm r t) (fun t _ => hn t)
    (by obtain ⟨t,ht'⟩ := ht; exact ⟨t,Subgroup.mem_top _,ht'⟩) x hx
  exact (comm_conjugate_fix hc hm ha r hr k (hrc k hk) y).symm.mul_right (hc z hz k)

end DihedralObstruction

/- Construction of the flag over the algebraic closure -/

open OMA.S_mo_69397 DihedralGroup
open scoped commutatorElement

namespace DihedralObstruction

variable {n : ℕ} {U : Subgroup (Ambient n)}
noncomputable local instance geometryTop : TopologicalSpace U := groupTop U

theorem nontrivial_level {h : IsConnectedUnipotent U} {H : Subgroup U}
    (hh : countOn (fr h) H ≠ 1) : H ≠ ⊥ := by
  rintro rfl
  exact hh (by simp [countOn])

theorem build_flag {h : IsConnectedUnipotent U} {d : D →* U} (p : Points h d) :
    ∃ F : Flag U, d (r 1) ∈ F.K := by
  have ht := p.total
  obtain ⟨K,sk,knorm,hg⟩ := (topStable h).descend (nontrivial_level (by omega)) inferInstance
  have hK : countOn (fr h) K = 8 := by have := sk.count; omega
  have hg' : ∀ g x : U, ⁅g,x⁆ ∈ K := fun g x => hg g x (Subgroup.mem_top _)
  obtain ⟨N,sn,hnorm,hk⟩ := sk.low.descend (nontrivial_level (by omega)) knorm
  have hN : countOn (fr h) N = 4 := by have := sn.count; omega
  obtain ⟨C,sc,cnorm,hn⟩ := sn.low.descend (nontrivial_level (by omega)) hnorm
  have hC : countOn (fr h) C = 2 := by have := sc.count; omega
  obtain ⟨B,sb,_,hb⟩ := sc.low.descend (nontrivial_level (by omega)) cnorm
  have he := sb.low.one (by have := sb.count; omega)
  subst B
  have hc : ∀ x ∈ C, ∀ g : U, Commute g x :=
    fun x hx g => commutatorElement_eq_one_iff_commute.mp (hb g x hx)
  obtain ⟨hr,g,k,hk',he'⟩ := p.second sk hk
  have hne : d (r 2) ∉ C := fun hx => p.noninv (sb.involutions _ hx)
  have hcomm : ⁅g,k⁆ ∉ C := by
    rcases he' with e | e
    · rwa [e]
    · rwa [e,C.inv_mem_iff]
  have hi : ∃ x ∈ N, x⁻¹ ≠ x := ⟨_,hr,p.noninv⟩
  rcases central_cases sn sc hc hn hk hg' ⟨g,k,hk',hcomm⟩ with hkn | ⟨hm,ha⟩
  · exact assemble sk sn sc sb hc hkn hn hk hg' hi _ (p.rotation sk hkn hr)
  have hrt : ∃ x, ⁅d (r 1),x⁆ ∉ C := by
    refine ⟨d (sr 0),?_⟩
    rw [← map_commutatorElement,show (⁅r 1,sr 0⁆ : D) = r 2 by decide]
    exact hne
  obtain ⟨J,sj,sn',hjn⟩ := replace_level sk sn sc hc hn hm ha (d (r 1))
    (rotation_central p sc sb hc hn hm) (p.fixed_point _) hrt ht
  exact assemble sj sn' sc sb hc hjn hn (fun g x _ => hm g x)
    (fun g x => sn'.le (hm g x)) hi _ (p.rotation sj hjn hr)

theorem geometry : GeometricStep := by
  intro m V hv e
  exact build_flag (points_of_equiv hv e)

end DihedralObstruction

/- The dihedral counterexample in any universe -/

open DihedralObstruction DihedralGroup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69397.main) := by
  intro h
  obtain ⟨n, U, hU, ⟨e⟩⟩ := h 2 (ULift (DihedralGroup 8)) (by
    apply IsPGroup.of_card (n := 4)
    rw [Nat.card_congr Equiv.ulift, DihedralGroup.nat_card]
    decide)
  let d : DihedralGroup 8 ≃* U.comap (extend n) := MulEquiv.ulift.symm.trans e
  obtain ⟨F, hr⟩ := geometry n U hU d
  apply noRotation F (((extend n).subgroupComap U).comp d.toMonoidHom) _ hr
  intro x y he
  apply d.injective
  apply Subtype.ext
  exact extendInjective n (congrArg Subtype.val he)
