import OMAStatements.S_mo_312562

open OMA.S_mo_312562

noncomputable section
open Filter Module
open scoped TensorProduct
universe u

namespace Divisors

variable {k K : Type u} [Field k] [CommRing K] [Algebra k K]
  {I J : Type} [Fintype J]

/- The first two Koszul equations are all we need. We allow all ordered
pairs in degree two, as the contracting identity still holds on cycles.
Every multiple of a cycle by a variable is a boundary. Bounded generation
therefore gives exactness in high degrees. -/
section Koszul
variable (M : Gr k I)

def d₀ (n : ℕ) : M.V n →ₗ[k] (I → M.V (n+1)) :=
  LinearMap.pi (M.X n)

def d₁ (n : ℕ) : (I → M.V n) →ₗ[k] (I × I → M.V (n+1)) where
  toFun v ij := M.X n ij.1 (v ij.2) - M.X n ij.2 (v ij.1)
  map_add' v w := by ext; simp; abel
  map_smul' c v := by ext; simp [smul_sub]

def Z₁ (n : ℕ) := LinearMap.ker (d₁ M n)

def Z₂ (n : ℕ) : Submodule k (I × I → M.V n) where
  carrier := {w | ∀ i j l, M.X n i (w (j,l)) - M.X n j (w (i,l)) + M.X n l (w (i,j)) = 0}
  zero_mem' := by intro i j l; simp
  add_mem' := by
    intro w v hw hv i j l
    simp only [Pi.add_apply, map_add]
    rw [add_sub_add_comm, add_add_add_comm, hw i j l, hv i j l, add_zero]
  smul_mem' := by
    intro a w hw i j l
    simp only [Pi.smul_apply, map_smul, ← smul_sub, ← smul_add, hw i j l, smul_zero]

def ExactOne (n : ℕ) : Prop :=
  ∀ z : I → M.V (n+1), (∀ i j, M.X (n+1) i (z j) = M.X (n+1) j (z i)) →
    ∃ v : M.V n, ∀ i, M.X n i v = z i

def ExactTwo (n : ℕ) : Prop :=
  ∀ w ∈ Z₂ M (n+1), ∃ v : I → M.V n, ∀ i j,
    M.X n i (v j) - M.X n j (v i) = w (i,j)

lemma cycle₁ {n} {z : I → M.V n} :
    z ∈ Z₁ M n ↔ ∀ i j, M.X n i (z j) = M.X n j (z i) := by
  change d₁ M n z = 0 ↔ _
  constructor
  · intro h i j
    exact sub_eq_zero.mp (congrFun h (i,j))
  · intro h
    funext ⟨i,j⟩
    exact sub_eq_zero.mpr (h i j)

variable [Fintype I]
lemma eventual_one (h : M.Coherent) : ∀ᶠ n in atTop, ExactOne M n := by
  have hs : ∀ n i z, z ∈ Z₁ M n → (fun t => M.X n i (z t)) ∈ Z₁ M (n+1) := by
    intro n i z hz
    apply (cycle₁ M).2
    intro j l
    rw [M.comm n j i, M.comm n l i, (cycle₁ M).1 hz j l]
  filter_upwards [h I (Z₁ M) hs] with n hn
  have inc : Z₁ M (n+1) ≤ LinearMap.range (d₀ M n) := by
    refine hn.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,v,hv,rfl⟩
    exact ⟨v i, funext fun j => (cycle₁ M).1 hv j i⟩
  intro z hz
  obtain ⟨v,hv⟩ := inc ((cycle₁ M).2 hz)
  exact ⟨v, fun i => congrFun hv i⟩

lemma eventual_two (h : M.Coherent) : ∀ᶠ n in atTop, ExactTwo M n := by
  have hs : ∀ n i z, z ∈ Z₂ M n → (fun t => M.X n i (z t)) ∈ Z₂ M (n+1) := by
    intro n i z hz j l m
    rw [M.comm n j i, M.comm n l i, M.comm n m i, ← map_sub, ← map_add, hz j l m, map_zero]
  filter_upwards [h (I × I) (Z₂ M) hs] with n hn
  have inc : Z₂ M (n+1) ≤ LinearMap.range (d₁ M n) := by
    refine hn.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,v,hv,rfl⟩
    refine ⟨fun j => v (i,j), ?_⟩
    funext ⟨j,l⟩
    change M.X n j (v (i,l)) - M.X n l (v (i,j)) = M.X n i (v (j,l))
    have hh := hv i j l
    symm
    apply sub_eq_zero.mp
    convert hh using 1
    abel
  intro z hz
  obtain ⟨v,hv⟩ := inc hz
  exact ⟨v, fun i j => congrFun hv (i,j)⟩

end Koszul

variable (D : System k K I J) (c : J → k)

def pencil (c : J → k) (n : ℕ) := ∑ j, c j • D.f n j

/-- Scheme theoretic restriction, pushed forward to projective space. -/
def quotGr (c : J → k) : Gr k I where
  V n := D.B.V n ⧸ LinearMap.range (pencil D c n)
  X n i := Submodule.mapQ _ _ (D.B.X n i) (by
    rintro _ ⟨v, rfl⟩
    refine ⟨D.A.X n i v, ?_⟩
    simp only [pencil, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (c j • ·) ?_
    apply D.injB
    rw [D.mult, D.coordA, D.coordB, D.mult, smul_comm])
  comm := by
    intro n i j v
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    simp only [Submodule.mapQ_apply, D.B.comm n i j]

def quotientDim (c : J → k) := finrank k (H0 (quotGr D c))

lemma pencil_generic (n : ℕ) (v : D.A.V n) :
    D.b n (pencil D c n v) = (∑ j, c j • D.s j) • D.a n v := by
  simp only [pencil, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    D.mult, Finset.sum_smul, smul_assoc]

lemma pinj [IsDomain K] (hc : c ≠ 0) (n : ℕ) : Function.Injective (pencil D c n) := by
  have hn : ∑ j, c j • D.s j ≠ 0 := by
    intro h
    exact hc (funext (Fintype.linearIndependent_iff.mp D.indep c h))
  intro v w he
  have h := congrArg (D.b n) he
  rw [pencil_generic, pencil_generic] at h
  exact D.injA n (smul_right_injective _ hn h)

lemma pcomm (n : ℕ) (i : I) (v : D.A.V n) :
    D.B.X n i (pencil D c n v) = pencil D c (n+1) (D.A.X n i v) := by
  apply D.injB
  rw [D.coordB, pencil_generic, pencil_generic, D.coordA, smul_comm]

def q (n : ℕ) : D.B.V n →ₗ[k] (quotGr D c).V n :=
  (LinearMap.range (pencil D c n)).mkQ

lemma qsurj (n : ℕ) : Function.Surjective (q D c n) :=
  Submodule.mkQ_surjective _

lemma qzero {n : ℕ} (v : D.B.V n) :
    q D c n v = 0 ↔ ∃ u, pencil D c n u = v :=
  Submodule.Quotient.mk_eq_zero _

lemma qp (n : ℕ) (v : D.A.V n) : q D c n (pencil D c n v) = 0 :=
  (qzero D c _).2 ⟨v,rfl⟩

lemma qcomm (n : ℕ) (i : I) (v : D.B.V n) :
    (quotGr D c).X n i (q D c n v) = q D c (n+1) (D.B.X n i v) := rfl

def Separated (M : Gr k I) (n : ℕ) : Prop :=
  ∀ v : M.V n, (∀ i, M.X n i v = 0) → v = 0

lemma sep [IsDomain K] (hc : c ≠ 0) {n} (ha : ExactOne D.A n) : Separated (quotGr D c) n := by
  intro z hz
  obtain ⟨v,rfl⟩ := qsurj D c n z
  choose u hu using fun i => (qzero D c _).1 (hz i)
  have hh : ∀ i j, D.A.X (n+1) i (u j) = D.A.X (n+1) j (u i) := by
    intro i j
    apply pinj D c hc
    rw [← pcomm, ← pcomm, hu, hu, D.B.comm]
  obtain ⟨w, hw⟩ := ha u hh
  apply (qzero D c _).2
  refine ⟨w, ?_⟩
  obtain ⟨i,hi⟩ := D.nonzero
  have h : D.B.X n i (pencil D c n w) = D.B.X n i v := by
    rw [pcomm, hw, hu]
  apply D.injB
  apply smul_right_injective _ hi
  dsimp only
  rw [← D.coordB, ← D.coordB, h]

/- Lift a one-cycle of the quotient to B. Its defect comes from a two-cycle
of A, so we can correct the lift and apply exactness in B. -/
lemma descent [IsDomain K] (hc : c ≠ 0) {n} (hb : ExactOne D.B n) (ha : ExactTwo D.A (n+1)) :
    ExactOne (quotGr D c) n := by
  intro z hz
  choose v hv using fun i => qsurj D c (n+1) (z i)
  have hzero (ij : I × I) :
      q D c (n+2) (D.B.X (n+1) ij.1 (v ij.2) - D.B.X (n+1) ij.2 (v ij.1)) = 0 := by
    rw [map_sub, ← qcomm, ← qcomm, hv, hv, hz, sub_self]
  choose w hw using fun ij => (qzero D c _).1 (hzero ij)
  have hw' : w ∈ Z₂ D.A (n+2) := by
    intro i j l
    apply pinj D c hc
    simp only [map_add, map_sub, map_zero, ← pcomm, hw]
    rw [D.B.comm _ i j, D.B.comm _ i l, D.B.comm _ j l]
    abel
  obtain ⟨t, ht⟩ := ha w hw'
  let y := fun i => v i - pencil D c (n+1) (t i)
  have hy : ∀ i j, D.B.X (n+1) i (y j) = D.B.X (n+1) j (y i) := by
    intro i j
    have he := hw (i,j)
    rw [← ht, map_sub] at he
    simp only [y, map_sub, pcomm]
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm, he, sub_self]
  obtain ⟨b,hb'⟩ := hb y hy
  refine ⟨q D c n b, fun i => ?_⟩
  rw [qcomm, hb']
  simp only [y, map_sub, qp, sub_zero, hv]

/- An element of Adj gives images of the monomials of degree n+1. Its
equations make multiplication independent of the factor chosen first.
In high degree these images and the germ of a tail determine each other. -/
section Arrays
variable (M : Gr k I)

def Adj (n : ℕ) : Submodule k (Sym I (n+1) → M.V (n+1)) where
  carrier := {v | ∀ (t : Sym I n) i j, M.X (n+1) i (v (Sym.cons j t)) =
      M.X (n+1) j (v (Sym.cons i t))}
  zero_mem' := by intro t i j; simp
  add_mem' := by
    intro v w hv hw t i j
    simp only [Pi.add_apply, map_add, hv t i j, hw t i j]
  smul_mem' := by
    intro c v hv t i j
    simp only [Pi.smul_apply, map_smul, hv t i j]

def Next (n : ℕ) (v : Sym I n → M.V n) (w : Sym I (n+1) → M.V (n+1)) :=
  ∀ i t, w (Sym.cons i t) = M.X n i (v t)

lemma next_adj {n} {v : Sym I n → M.V n} {w : Sym I (n+1) → M.V (n+1)}
    (h : Next M n v w) : w ∈ Adj M n := by
  intro t i j
  rw [h, h, M.comm]

lemma prev_adj {n} {v : Sym I (n+1) → M.V (n+1)} {w : Sym I (n+2) → M.V (n+2)}
    (h : Next M (n+1) v w) : v ∈ Adj M n := by
  intro t i j
  rw [← h, ← h, Sym.cons_swap]

lemma extend_adj {n} {v : Sym I (n+1) → M.V (n+1)} (hv : v ∈ Adj M n) :
    ∃ w, Next M (n+1) v w := by
  choose a b hab using fun t : Sym I (n+2) => Sym.exists_eq_cons_of_succ t
  refine ⟨fun t => M.X _ (a t) (v (b t)), ?_⟩
  intro i s
  have h := congrArg Subtype.val (hab (Sym.cons i s))
  change i ::ₘ s.val = a (Sym.cons i s) ::ₘ (b (Sym.cons i s)).val at h
  rcases Multiset.cons_eq_cons.mp h with ⟨e,f⟩ | ⟨_,t,ht,ht'⟩
  · exact congrArg₂ (fun j t => M.X _ j (v t)) e.symm (Subtype.ext f.symm)
  · have hc : t.card = n := by
      have hh := s.property
      rw [ht, Multiset.card_cons] at hh
      exact Nat.succ.inj hh
    let u : Sym I n := ⟨t,hc⟩
    exact (congrArg (fun z => M.X _ (a (Sym.cons i s)) (v z))
      (show b (Sym.cons i s) = Sym.cons i u from Subtype.ext ht')).trans
        ((hv u _ _).trans (congrArg (fun z => M.X _ i (v z)) (Subtype.ext ht.symm)))

def Good (n : ℕ) : Submodule k (Arrays M) where
  carrier := {v | ∀ m ≥ n, Next M m (v m) (v (m+1))}
  zero_mem' := fun _ _ _ _ => (map_zero _).symm
  add_mem' := by
    intro v w hv hw m hm i t
    simp only [Pi.add_apply, map_add, hv m hm i t, hw m hm i t]
  smul_mem' := by
    intro c v hv m hm i t
    simp only [Pi.smul_apply, map_smul, hv m hm i t]

def readAt (n : ℕ) : Good M (n+1) →ₗ[k] Adj M n where
  toFun v := ⟨v.val (n+1), prev_adj M (v.property _ le_rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def germ (n : ℕ) : Good M n →ₗ[k] H0 M where
  toFun v := ⟨(transient M).mkQ v.val, v.val, eventually_atTop.mpr ⟨n, v.property⟩, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma extend_forever (n : ℕ) : Function.Surjective (readAt M n) := by
  have step' (l : ℕ) (v : Adj M l) : ∃ w : Adj M (l+1), Next M (l+1) v.val w.val := by
    obtain ⟨w,hw⟩ := extend_adj M v.property
    exact ⟨⟨w,next_adj M hw⟩,hw⟩
  choose next hn using step'
  intro v
  let a : Arrays M
    | 0 => 0
    | l+1 => if h : n ≤ l then
        (Nat.leRecOn (C := fun m => ↥(Adj M m)) h (fun {m} => next m) v).val else 0
  have ha : a ∈ Good M (n+1) := by
    rintro (_|l) hl
    · omega
    have h : n ≤ l := Nat.le_of_succ_le_succ hl
    simp only [a, dif_pos h, dif_pos (Nat.le_succ_of_le h), Nat.leRecOn_succ h]
    exact hn _ _
  refine ⟨⟨a,ha⟩, Subtype.ext ?_⟩
  change a (n+1) = v.val
  simp only [a, dif_pos le_rfl, Nat.leRecOn_self]

lemma back_one (n : ℕ) (h : ExactOne M n) (v : Arrays M)
    (hv : v ∈ Good M (n+1)) :
    ∃ w ∈ Good M n, (transient M).mkQ w = (transient M).mkQ v := by
  have hadj := prev_adj M (hv _ le_rfl)
  choose z hz using fun t : Sym I n => h (fun i => v (n+1) (Sym.cons i t)) (hadj t)
  let w := Function.update v n z
  have he (m : ℕ) (hm : n < m) : w m = v m := Function.update_of_ne hm.ne' _ _
  refine ⟨w, ?_, (Submodule.Quotient.eq _).2 ?_⟩
  · intro m hm
    obtain rfl | hm := hm.eq_or_lt
    · rw [he _ (Nat.lt_succ_self _)]
      change Next M n (Function.update v n z n) _
      rw [Function.update_self]
      exact fun i t => (hz t i).symm
    · rw [he _ hm, he _ (Nat.lt_succ_of_lt hm)]
      exact hv m hm
  · apply eventually_atTop.mpr
    exact ⟨n+1, fun m hm => by simp only [Pi.sub_apply, he m hm, sub_self]⟩

lemma onto_germ (n : ℕ) (h : ∀ l ≥ n, ExactOne M l) :
    Function.Surjective (germ M n) := by
  rintro ⟨_,v,hv,rfl⟩
  obtain ⟨m, hm⟩ := eventually_atTop.mp hv
  let t := max m n
  have aux (l : ℕ) (hlt : l ≤ t) : n ≤ l →
      ∃ w ∈ Good M l, (transient M).mkQ w = (transient M).mkQ v := by
    induction hlt using Nat.decreasingInduction with
    | self => exact fun _ => ⟨v, fun i hi => hm i (le_trans (le_max_left _ _) hi), rfl⟩
    | of_succ l _ ih =>
      intro hl
      obtain ⟨w,hw,he⟩ := ih (Nat.le_succ_of_le hl)
      obtain ⟨z,hz,hz'⟩ := back_one M l (h l hl) w hw
      exact ⟨z,hz,hz'.trans he⟩
  obtain ⟨w,hw,he⟩ := aux n (le_max_right _ _) le_rfl
  exact ⟨⟨w,hw⟩, Subtype.ext he⟩

lemma kernel_eq (n : ℕ) (h : ∀ l ≥ n+1, Separated M l) :
    LinearMap.ker (readAt M n) = LinearMap.ker (germ M (n+1)) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
  change v.val (n+1) = 0 ↔ Submodule.Quotient.mk v.val = (0 : Arrays M ⧸ transient M)
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hz
    refine eventually_atTop.mpr ⟨n+1, ?_⟩
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact hz
    | succ l hl ih =>
      funext t
      obtain ⟨i,t,rfl⟩ := Sym.exists_eq_cons_of_succ t
      rw [v.property l hl i t, ih, Pi.zero_apply, map_zero, Pi.zero_apply]
  · intro hz
    obtain ⟨m,hm⟩ := eventually_atTop.mp hz
    have aux (l : ℕ) (hl : l ≤ max m (n+1)) : n+1 ≤ l → v.val l = 0 := by
      induction hl using Nat.decreasingInduction with
      | self => exact fun _ => hm _ (le_max_left _ _)
      | of_succ l _ ih =>
        intro hn
        funext t
        apply h l hn
        intro i
        rw [← v.property l hn i t, ih (Nat.le_succ_of_le hn), Pi.zero_apply]
    exact aux _ (le_max_right _ _) le_rfl

lemma sections (n : ℕ) (h : ∀ m ≥ n, Separated M m ∧ ExactOne M m) :
    Nonempty (Adj M n ≃ₗ[k] H0 M) := by
  have hh : ∀ m ≥ n+1, Separated M m ∧ ExactOne M m :=
    fun m hm => h m (Nat.le_of_succ_le hm)
  have e := (readAt M n).quotKerEquivOfSurjective (extend_forever M n)
  rw [kernel_eq M n (fun m hm => (hh m hm).1)] at e
  exact ⟨e.symm.trans ((germ M (n+1)).quotKerEquivOfSurjective
    (onto_germ M _ fun m hm => (hh m hm).2))⟩

end Arrays

/- Use unknowns v for representatives in B and y for the defects in A.
The single equation diff v = pencil y is linear in the unknowns.
Forgetting the lifts has a kernel of dimension independent of c. -/
section Reduction

abbrev Rows (I : Type) (n : ℕ) := Sym I n × I × I

abbrev Columns (n : ℕ) :=
  (Sym I (n+1) → D.B.V (n+1)) × (Rows I n → D.A.V (n+2))

abbrev Values (n : ℕ) := Rows I n → D.B.V (n+2)

def diff (M : Gr k I) (n : ℕ) :
    (Sym I (n+1) → M.V (n+1)) →ₗ[k] (Rows I n → M.V (n+2)) where
  toFun v r := M.X _ r.2.1 (v (Sym.cons r.2.2 r.1)) -
    M.X _ r.2.2 (v (Sym.cons r.2.1 r.1))
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [smul_sub]

def fixedPart (n : ℕ) : Columns D n →ₗ[k] Values D n :=
  diff D.B n ∘ₗ LinearMap.fst k _ _

def variablePart (n : ℕ) (j : J) : Columns D n →ₗ[k] Values D n where
  toFun z r := D.f (n+2) j (z.2 r)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def test (n : ℕ) : Columns D n →ₗ[k] Values D n :=
  fixedPart D n - ∑ j, c j • variablePart D n j

lemma test_apply (n : ℕ) (z : Columns D n) (r : Rows I n) :
    test D c n z r = diff D.B n z.1 r - pencil D c (n+2) (z.2 r) := by
  simp [test, fixedPart, pencil, LinearMap.sum_apply, Finset.sum_apply, variablePart]

lemma mem_test (n : ℕ) (z : Columns D n) :
    z ∈ LinearMap.ker (test D c n) ↔
    ∀ r, diff D.B n z.1 r = pencil D c (n+2) (z.2 r) := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [test_apply, Pi.zero_apply, sub_eq_zero]

def forget (n : ℕ) : LinearMap.ker (test D c n) →ₗ[k]
    (Sym I (n+1) → (quotGr D c).V (n+1)) where
  toFun z t := q D c _ (z.val.1 t)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma diff_q (n : ℕ) (v : Sym I (n+1) → D.B.V (n+1)) :
    (fun t => q D c _ (v t)) ∈ Adj (quotGr D c) n ↔
      ∀ r, q D c (n+2) (diff D.B n v r) = 0 := by
  constructor
  · rintro h ⟨t,i,j⟩
    simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, map_sub, ← qcomm,
      sub_eq_zero]
    exact h t i j
  · intro h t i j
    have he := h (t,i,j)
    simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, map_sub, ← qcomm,
      sub_eq_zero] at he
    exact he

lemma range_forget (n : ℕ) : LinearMap.range (forget D c n) = Adj (quotGr D c) n := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    apply (diff_q D c n z.val.1).2
    intro r
    rw [(mem_test D c n _).1 z.property r, qp]
  · intro w hw
    choose v hv using fun t => qsurj D c _ (w t)
    have hz := (diff_q D c n v).1 (by simp only [hv]; exact hw)
    choose y hy using fun r => (qzero D c _).1 (hz r)
    exact ⟨⟨(v,y), (mem_test D c n _).2 fun r => (hy r).symm⟩, funext hv⟩

def relations (n : ℕ) : (Sym I (n+1) → D.A.V (n+1)) →ₗ[k] LinearMap.ker (test D c n) where
  toFun t := ⟨(fun a => pencil D c _ (t a), diff D.A n t), by
    apply (mem_test D c n _).2
    intro r
    simp [diff, pcomm]⟩
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (funext fun a => map_add _ (x a) (y a)) (map_add _ x y)
  map_smul' a x := by
    apply Subtype.ext
    exact Prod.ext (funext fun t => map_smul _ a (x t)) (map_smul _ a x)

variable [IsDomain K]

lemma rel_inj (n : ℕ) (hc : c ≠ 0) : Function.Injective (relations D c n) := by
  intro x y he
  exact funext fun t => pinj D c hc _ (congrArg (fun z => z.val.1 t) he)

lemma ker_forget (n : ℕ) (hc : c ≠ 0) :
    LinearMap.ker (forget D c n) = LinearMap.range (relations D c n) := by
  apply le_antisymm
  · intro z hz
    choose v hv using fun t =>
      (qzero D c (z.val.1 t)).1 (congrFun (LinearMap.mem_ker.mp hz) t)
    have he : (relations D c n v).val.1 = z.val.1 := funext hv
    refine ⟨v, Subtype.ext (Prod.ext he ?_)⟩
    funext r
    apply pinj D c hc
    rw [← (mem_test D c n _).1 (relations D c n v).property r,
      ← (mem_test D c n _).1 z.property r, he]
  · rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun t => qp D c _ (v t))

variable [Fintype I]

lemma dim_formula (n : ℕ) (hc : c ≠ 0)
    (h : ∀ m ≥ n, Separated (quotGr D c) m ∧ ExactOne (quotGr D c) m) :
    quotientDim D c + finrank k (Sym I (n+1) → D.A.V (n+1)) = finrank k (LinearMap.ker (test D c n)) := by
  obtain ⟨e⟩ := sections (quotGr D c) n h
  have hh := (forget D c n).finrank_range_add_finrank_ker
  rw [range_forget, ker_forget D c n hc, LinearMap.finrank_range_of_inj (rel_inj D c n hc),
    e.finrank_eq] at hh
  exact hh

end Reduction

open TensorProduct

/- Transport the same bounds through tensor products. The tensor product
of the residue field with the function field need only be a domain. -/
section BaseChange
variable (L : Type u) [Field L] [Algebra k L]

abbrev extendGr (M : Gr k I) : Gr L I where
  V n := L ⊗[k] M.V n
  X n i := (M.X n i).baseChange L
  comm := by
    intro n i j v
    have h : M.X (n+1) i ∘ₗ M.X n j = M.X (n+1) j ∘ₗ M.X n i :=
      LinearMap.ext (M.comm n i j)
    have hL := congrArg (fun t => LinearMap.baseChange L t) h
    simp only [LinearMap.baseChange_comp] at hL
    exact LinearMap.congr_fun hL v

section Linear
variable {U V W : Type u} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

lemma extend_exact (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    (h : ∀ x, g x = 0 → ∃ y, f y = x)
    (v : L ⊗[k] V) (hv : g.baseChange L v = 0) :
    ∃ u, f.baseChange L u = v := by
  obtain ⟨w,rfl⟩ := (Module.Flat.lTensor_exact L g.exact_subtype_ker_map v).1 hv
  clear hv
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y, by rw [map_add, hx, hy, map_add]⟩
  | tmul t z =>
    obtain ⟨u,hu⟩ := h z.val z.property
    exact ⟨t ⊗ₜ[k] u, by rw [LinearMap.baseChange_tmul, hu]; rfl⟩

variable {r : ℕ}
def extendMap (a : U →ₗ[k] (Fin r → K)) :
    (L ⊗[k] U) →ₗ[L] (Fin r → L ⊗[k] K) :=
  (piRight k L L (fun _ : Fin r => K)).toLinearMap ∘ₗ a.baseChange L

lemma extend_inj (a : U →ₗ[k] (Fin r → K)) (ha : Function.Injective a) :
    Function.Injective (extendMap L a) :=
  (piRight k L L (fun _ : Fin r => K)).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := L) a ha)

lemma extend_mul {a : U →ₗ[k] (Fin r → K)} {b : V →ₗ[k] (Fin r → K)}
    {f : U →ₗ[k] V} {s : K} (h : ∀ x, b (f x) = s • a x) (v : L ⊗[k] U) :
    extendMap L b (f.baseChange L v) = ((1 : L) ⊗ₜ[k] s) • extendMap L a v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  | tmul t z =>
    funext i
    simp only [extendMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      h, piRight_apply, piRightHom_tmul, Pi.smul_apply, smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Linear

abbrev extendSys : System L (L ⊗[k] K) I J where
  A := extendGr L D.A
  B := extendGr L D.B
  r := D.r
  x i := (1 : L) ⊗ₜ[k] D.x i
  nonzero := by
    obtain ⟨i,hi⟩ := D.nonzero
    refine ⟨i, fun hz => hi ?_⟩
    apply Module.Flat.tensorProduct_mk_injective k K L
    rw [map_zero]
    exact hz
  s j := (1 : L) ⊗ₜ[k] D.s j
  indep := Module.Flat.linearIndependent_one_tmul D.indep
  a n := extendMap L (D.a n)
  b n := extendMap L (D.b n)
  injA n := extend_inj L _ (D.injA n)
  injB n := extend_inj L _ (D.injB n)
  coordA n i := extend_mul L (D.coordA n i)
  coordB n i := extend_mul L (D.coordB n i)
  f n j := (D.f n j).baseChange L
  mult n j := extend_mul L (D.mult n j)

def d₂ (M : Gr k I) (n : ℕ) :
    (I × I → M.V n) →ₗ[k] (I × I × I → M.V (n+1)) where
  toFun w
    | (i,j,l) => M.X n i (w (j,l)) - M.X n j (w (i,l)) + M.X n l (w (i,j))
  map_add' w v := by
    funext ⟨i,j,l⟩
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' a w := by
    funext ⟨i,j,l⟩
    simp [smul_sub, smul_add]

def spread (T : Type) [Fintype T] (U : Type u) [AddCommGroup U] [Module k U] :
    (L ⊗[k] (T → U)) ≃ₗ[L] (T → L ⊗[k] U) := by
  classical exact piRight k L L (fun _ : T => U)

lemma spread_tmul {T : Type} [Fintype T] {U : Type u} [AddCommGroup U] [Module k U]
    (t : L) (z : T → U) : spread (k := k) L T U (t ⊗ₜ[k] z) = fun i => t ⊗ₜ[k] z i := by
  classical
  simp [spread, piRight_apply]

variable [Fintype I] (M : Gr k I)

lemma d₀_ext (n : ℕ) (v : L ⊗[k] M.V n) :
    spread L I _ ((d₀ M n).baseChange L v) = d₀ (extendGr L M) n v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul t z => rw [LinearMap.baseChange_tmul, spread_tmul]; rfl

lemma d₁_ext (n : ℕ) (v : L ⊗[k] (I → M.V n)) :
    spread L (I × I) _ ((d₁ M n).baseChange L v) =
      d₁ (extendGr L M) n (spread L I _ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul t z =>
    rw [LinearMap.baseChange_tmul, spread_tmul, spread_tmul]
    funext ⟨i,j⟩
    exact TensorProduct.tmul_sub _ _ _

lemma d₂_ext (n : ℕ) (v : L ⊗[k] (I × I → M.V n)) :
    spread L (I × I × I) _ ((d₂ M n).baseChange L v) =
      d₂ (extendGr L M) n (spread L (I × I) _ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul t z =>
    rw [LinearMap.baseChange_tmul, spread_tmul, spread_tmul]
    funext ⟨i,j,l⟩
    change t ⊗ₜ[k] (M.X n i (z (j,l)) - M.X n j (z (i,l)) + M.X n l (z (i,j))) = _
    rw [tmul_add, tmul_sub]
    rfl

lemma extend_one {n} (h : ExactOne M n) : ExactOne (extendGr L M) n := by
  intro w hw
  obtain ⟨v,rfl⟩ := (spread (k := k) L I (M.V (n+1))).surjective w
  have hv : (d₁ M (n+1)).baseChange L v = 0 := by
    apply (spread (k := k) L (I × I) (M.V (n+2))).injective
    rw [d₁_ext, map_zero]
    exact (cycle₁ _).2 hw
  have hh : ∀ x, d₁ M (n+1) x = 0 → ∃ y, d₀ M n y = x := by
    intro x hx
    obtain ⟨y,hy⟩ := h x ((cycle₁ _).1 hx)
    exact ⟨y, funext hy⟩
  obtain ⟨u,hu⟩ := extend_exact L _ _ hh v hv
  exact ⟨u, fun i => congrFun ((d₀_ext L M n u).symm.trans (congrArg (spread L I _) hu)) i⟩

lemma extend_two {n} (h : ExactTwo M n) : ExactTwo (extendGr L M) n := by
  intro w hw
  obtain ⟨v,rfl⟩ := (spread (k := k) L (I × I) (M.V (n+1))).surjective w
  have hv : (d₂ M (n+1)).baseChange L v = 0 := by
    apply (spread (k := k) L (I × I × I) (M.V (n+2))).injective
    rw [d₂_ext, map_zero]
    funext ⟨i,j,l⟩
    exact hw i j l
  have hh : ∀ x, d₂ M (n+1) x = 0 → ∃ y, d₁ M n y = x := by
    intro x hx
    obtain ⟨y,hy⟩ := h x (fun i j l => congrFun hx (i,j,l))
    exact ⟨y, funext fun ⟨i,j⟩ => hy i j⟩
  obtain ⟨u,hu⟩ := extend_exact L _ _ hh v hv
  refine ⟨spread L I _ u, fun i j => ?_⟩
  exact congrFun ((d₁_ext L M n u).symm.trans (congrArg (spread L (I × I) _) hu)) (i,j)

end BaseChange

section Universal
variable {K : Type u} [Field K] [Algebra k K] [Fintype I] (D : System k K I J)

def Bound (n : ℕ) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)]
    (c : J → L), c ≠ 0 → ∀ m ≥ n,
      Separated (fiber D c) m ∧ ExactOne (fiber D c) m

lemma uniform (ha : D.A.Coherent) (hb : D.B.Coherent) : ∃ n, Bound D n := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (((eventual_one D.A ha).and (eventual_one D.B hb)).and (eventual_two D.A ha))
  refine ⟨n, ?_⟩
  intro L _ _ _ c hc m hm
  exact ⟨sep (extendSys D L) c hc (extend_one L D.A (hn m hm).1.1),
    descent (extendSys D L) c hc (extend_one L D.B (hn m hm).1.2)
      (extend_two L D.A (hn (m+1) (Nat.le_succ_of_le hm)).2)⟩

lemma finite_sections {n : ℕ} (hn : Bound D n)
    (L : Type u) [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)] (c : J → L) (hc : c ≠ 0) :
    FiniteDimensional L (H0 (fiber D c)) := by
  obtain ⟨e⟩ := sections (fiber D c) n (hn L c hc)
  exact e.finiteDimensional

end Universal

/- Choose a full rank minor at one point. Its determinant is defined over
the ground field and can be tested over any other residue field. -/
section Minors
variable {m n : Type} [Fintype m] [Fintype n]

omit [Fintype m] in
lemma select_vectors {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (v : m → V) (r : ℕ) (h : finrank k (Submodule.span k (Set.range v)) = r) :
    ∃ s : Fin r → m, Submodule.span k (Set.range (v ∘ s)) =
        Submodule.span k (Set.range v) ∧ LinearIndependent k (v ∘ s) := by
  subst r
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range v)
  choose s he using hf
  refine ⟨s, ?_⟩
  rw [show v ∘ s = f from funext he]
  exact ⟨hs,hi⟩

lemma minor (A : Matrix m n k) :
    ∃ (r : Fin A.rank → m) (s : Fin A.rank → n), (A.submatrix r s).det ≠ 0 := by
  obtain ⟨s,hs,_⟩ := select_vectors A.col A.rank A.rank_eq_finrank_span_cols.symm
  let B := A.submatrix id s
  have hB : B.rank = A.rank := by
    refine B.rank_eq_finrank_span_cols.trans (Eq.trans ?_ A.rank_eq_finrank_span_cols.symm)
    rw [← hs]; rfl
  obtain ⟨r,_,hr⟩ := select_vectors B.row A.rank (B.rank_eq_finrank_span_row.symm.trans hB)
  refine ⟨r,s, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  exact hr

open MvPolynomial

omit [Fintype J] in
lemma rank_open (A : Matrix m n (MvPolynomial J k))
    {L : Type u} [Field L] [Algebra k L] (c : J → L) :
    ∃ p : MvPolynomial J k, aeval c p ≠ 0 ∧
      ∀ (F : Type u) [Field F] [Algebra k F] (d : J → F), aeval d p ≠ 0 →
        (A.map (aeval c)).rank ≤ (A.map (aeval d)).rank := by
  obtain ⟨r,s,h⟩ := minor (A.map (aeval c))
  refine ⟨(A.submatrix r s).det, ?_, ?_⟩
  · rw [AlgHom.map_det]
    exact h
  · intro F _ _ d hd
    have h' : ((A.map (aeval d)).submatrix r s).det ≠ 0 := by
      rw [AlgHom.map_det] at hd
      exact hd
    have hle := (A.map (aeval d)).rank_submatrix_le r s
    rw [Matrix.rank_of_det_ne_zero h', Fintype.card_fin] at hle
    exact hle

end Minors

section Matrix
open MvPolynomial
variable {U V : Type u} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def after (a : U →ₗ[k] V) (b : J → U →ₗ[k] V)
    {L : Type u} [Field L] [Algebra k L] (c : J → L) :=
  a.baseChange L - ∑ j, c j • (b j).baseChange L

def polynomials (a : U →ₗ[k] V) (b : J → U →ₗ[k] V) :
    Matrix (Fin (finrank k V)) (Fin (finrank k U)) (MvPolynomial J k) :=
  let e := finBasis k U
  let f := finBasis k V
  Matrix.of fun i l => C (LinearMap.toMatrix e f a i l) -
    ∑ j, X j * C (LinearMap.toMatrix e f (b j) i l)

lemma rank_after (a : U →ₗ[k] V) (b : J → U →ₗ[k] V)
    {L : Type u} [Field L] [Algebra k L] (c : J → L) :
    ((polynomials a b).map (aeval c)).rank + finrank L (LinearMap.ker (after a b c)) =
      finrank k U := by
  let e := Algebra.TensorProduct.basis L (finBasis k U)
  let f := Algebra.TensorProduct.basis L (finBasis k V)
  have he : (polynomials a b).map (aeval c) = LinearMap.toMatrix e f (after a b c) := by
    dsimp only [e, f, after]
    rw [map_sub (LinearMap.toMatrix e f), map_sum]
    simp only [map_smul, e, f, LinearMap.toMatrix_baseChange]
    ext i l
    simp only [polynomials, Matrix.of_apply, Matrix.map_apply, map_sub, map_sum, map_mul,
      aeval_C, aeval_X, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, Matrix.rank_eq_finrank_range_toLin _ f e, Matrix.toLin_toMatrix,
    LinearMap.finrank_range_add_finrank_ker, finrank_baseChange]

end Matrix

/- Identify the matrix after specialization with the test on the extended
graded modules by commuting tensor products with finite products. -/
section Comparison
open scoped Classical
variable [Fintype I] (L : Type u) [Field L] [Algebra k L]

def splitColumns (n : ℕ) :
    (L ⊗[k] Columns D n) ≃ₗ[L] Columns (extendSys D L) n :=
  prodRight k L L _ _ ≪≫ₗ
    LinearEquiv.prodCongr (spread (k := k) L _ _) (spread (k := k) L _ _)

def splitRows (n : ℕ) :
    (L ⊗[k] Values D n) ≃ₗ[L] Values (extendSys D L) n :=
  spread (k := k) L _ _

variable {L}

lemma compare_test (n : ℕ) (d : J → L) :
    test (extendSys D L) d n ∘ₗ (splitColumns D L n).toLinearMap =
      (splitRows D L n).toLinearMap ∘ₗ after (fixedPart D n) (variablePart D n) d := by
  apply AlgebraTensorModule.ext
  intro t z
  funext r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, test_apply]
  have left : splitColumns D L n (t ⊗ₜ[k] z) =
      ((fun i => t ⊗ₜ[k] z.1 i), fun i => t ⊗ₜ[k] z.2 i) := by
    simp only [splitColumns, LinearEquiv.trans_apply, prodRight_tmul,
      LinearEquiv.prodCongr_apply, spread_tmul]
  simp only [LinearEquiv.coe_coe, left, after, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.baseChange_tmul, map_sub, map_sum, map_smul,
    splitRows, spread_tmul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [diff, pencil, fixedPart, variablePart, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.fst_apply, extendSys, extendGr,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul, tmul_sub]

lemma compare_ker (n : ℕ) (d : J → L) :
    finrank L (LinearMap.ker (test (extendSys D L) d n)) =
      finrank L (LinearMap.ker (after (fixedPart D n) (variablePart D n) d)) := by
  have h := congrArg LinearMap.ker (compare_test D n d)
  rw [LinearEquiv.ker_comp, LinearMap.ker_comp] at h
  rw [← h, ← (splitColumns D L n).finrank_map_eq
    (Submodule.comap _ _), Submodule.map_comap_eq_of_surjective
      (splitColumns D L n).surjective]

end Comparison

section Semicontinuity
open MvPolynomial
variable {K : Type u} [Field K] [Algebra k K] [Fintype I] (D : System k K I J)

lemma formula {n : ℕ} (hn : Bound D n) {L : Type u}
    [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)] (d : J → L) (hd : d ≠ 0) :
    ((polynomials (fixedPart D n) (variablePart D n)).map (aeval d)).rank +
      (h0 D d + finrank k (Sym I (n+1) → D.A.V (n+1))) = finrank k (Columns D n) := by
  classical
  have hh := rank_after (fixedPart D n) (variablePart D n) d
  have hs := dim_formula (extendSys D L) d n hd (hn L d hd)
  have he : finrank L (Sym I (n+1) → (extendSys D L).A.V (n+1)) =
      finrank k (Sym I (n+1) → D.A.V (n+1)) :=
    (spread (k := k) L (Sym I (n+1)) (D.A.V (n+1))).finrank_eq.symm.trans
      finrank_baseChange
  rw [← compare_ker D n d, ← hs, he] at hh
  exact hh

lemma upper {n : ℕ} (hn : Bound D n) : Upper D := by
  intro j L _ _ _ c hc
  have nz {F : Type u} [Field F] (d : J → F) (h : d j = 1) : d ≠ 0 := fun hd =>
    zero_ne_one ((congrFun hd j).symm.trans h)
  obtain ⟨p,hp,h⟩ := rank_open (polynomials (fixedPart D n) (variablePart D n)) c
  refine ⟨p,hp,?_⟩
  intro F _ _ _ d hd he
  have hle := h F d he
  have h1 := formula D hn c (nz c hc)
  have h2 := formula D hn d (nz d hd)
  omega

end Semicontinuity

/- A relation in the tensor product with a filtered colimit can be tested
at a finite stage. No injectivity of the transition maps is required. -/
section Limits
variable {R : Type u} [CommRing R] {V : ℕ → Type u}
  [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]

lemma directed (g : ∀ n, V n →ₗ[R] V (n+1)) :
    DirectedSystem V (fun i j h => iterate g i j h) := by
  constructor
  · intro i x
    simp only [iterate, Nat.leRec_self, LinearMap.id_apply]
  · intro m j i hij hjm x
    induction m, hjm using Nat.le_induction with
    | base => simp only [iterate, Nat.leRec_self, LinearMap.id_apply]
    | succ l hl ih =>
      have rec_eq (a : ℕ) (ha : a ≤ l) (v : V a) :
          iterate g a (l+1) (Nat.le_succ_of_le ha) v = g l (iterate g a l ha v) := by
        unfold iterate
        rw [Nat.leRec_succ _ _ ha]
        rfl
      rw [rec_eq _ hl, rec_eq i (hij.trans hl), ih]

open TensorProduct Module.DirectLimit

lemma square {P Q A B : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (a : A →ₗ[R] B) (f : P →ₗ[R] Q) (x : A ⊗[R] P) :
    f.lTensor B (a.rTensor P x) = a.rTensor Q (f.lTensor A x) := by
  exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor A a f).trans
    (LinearMap.rTensor_comp_lTensor A a f).symm) x

lemma flat_limit (g : ∀ n, V n →ₗ[R] V (n+1)) (hf : ∀ n, Module.Flat R (V n)) :
    Module.Flat R (Module.DirectLimit V (iterate g)) := by
  let t := iterate g
  let : DirectedSystem V (fun i j h => t i j h) := directed g
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro P Q _ _ _ _ f hinj x y he
  obtain ⟨i,v,w,hv,hw⟩ := exists_of₂ (directLimitLeft t P x) (directLimitLeft t P y)
  have hx : (of R ℕ V t i).rTensor P v = x :=
    (directLimitLeft t P).injective ((directLimitLeft_rTensor_of t P v).trans hv)
  have hy : (of R ℕ V t i).rTensor P w = y :=
    (directLimitLeft t P).injective ((directLimitLeft_rTensor_of t P w).trans hw)
  rw [← hx, ← hy, square, square] at he
  have hh := congrArg (directLimitLeft t Q) he
  rw [directLimitLeft_rTensor_of, directLimitLeft_rTensor_of] at hh
  obtain ⟨j,hj,hvw⟩ := exists_eq_of_of_eq hh
  rw [← square, ← square] at hvw
  let := hf j
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := V j) f hinj hvw
  apply (directLimitLeft t P).injective
  rw [← hv, ← hw]
  let s := fun (a b : ℕ) (h : a ≤ b) => (t a b h).rTensor P
  exact (of_f (f := s) (hij := hj) (x := v)).symm.trans
    ((congrArg (of R ℕ _ s j) h).trans of_f)

end Limits

/- A left inverse over the residue field lifts to a map whose composite
with the original map has unit determinant. Correct it by that inverse. -/
section Split
variable {R : Type u} [CommRing R] {U V : Type u} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]

lemma flat_coker [Module.Flat R V] (f : U →ₗ[R] V) (g : V →ₗ[R] U)
    (h : g ∘ₗ f = LinearMap.id) : Module.Flat R (V ⧸ LinearMap.range f) := by
  let p := LinearMap.range f
  let a := LinearMap.id - f ∘ₗ g
  have ha : p ≤ LinearMap.ker a := by
    rintro _ ⟨v,rfl⟩
    have hh : g (f v) = v := LinearMap.congr_fun h v
    simp [a, hh]
  apply Module.Flat.of_retract (p.liftQ a ha) p.mkQ
  ext v
  have hz : p.mkQ (f (g v)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_,rfl⟩
  change p.mkQ (a v) = p.mkQ v
  simp only [a, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, hz, sub_zero]

variable {L : Type u} [Field L] {U' V' : Type u} [AddCommGroup U'] [Module L U']
  [AddCommGroup V'] [Module L V']

lemma lift_splitting [Module.Free R U] [Module.Finite R U]
    {m n : ℕ} (e : R →+* L) (he : Function.Surjective e)
    (hl : ∀ z, IsUnit (e z) → IsUnit z)
    (a : Basis (Fin n) R U) (b : Basis (Fin m) R V)
    (a' : Basis (Fin n) L U') (b' : Basis (Fin m) L V')
    (f : U →ₗ[R] V) (f' : U' →ₗ[L] V')
    (h : (LinearMap.toMatrix a b f).map e = LinearMap.toMatrix a' b' f')
    (hi : Function.Injective f') : ∃ g : V →ₗ[R] U, g ∘ₗ f = LinearMap.id := by
  obtain ⟨g,hg⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  choose M hM using fun i j => he (LinearMap.toMatrix b' a' g i j)
  let N : Matrix (Fin n) (Fin m) R := Matrix.of M
  have hN : N.map e = LinearMap.toMatrix b' a' g := Matrix.ext fun i j => hM i j
  let r := Matrix.toLin b a N
  have det : e (LinearMap.det (r ∘ₗ f)) = 1 := by
    rw [← LinearMap.det_toMatrix a, LinearMap.toMatrix_comp a b a, RingHom.map_det,
      RingHom.mapMatrix_apply, Matrix.map_mul, h, LinearMap.toMatrix_toLin, hN,
      ← LinearMap.toMatrix_comp, hg, LinearMap.toMatrix_id, Matrix.det_one]
  have hu := (LinearMap.isUnit_iff_isUnit_det (r ∘ₗ f)).mpr (hl _ (det.symm ▸ isUnit_one))
  obtain ⟨t,ht⟩ := hu.exists_left_inv
  refine ⟨t ∘ₗ r, ?_⟩
  rw [LinearMap.comp_assoc]
  exact ht

end Split

section Incidence
variable {K : Type u} [Field K] [Algebra k K] (D : System k K I J)
variable {R L : Type u} [CommRing R] [Field L] [Algebra k R] [Algebra k L]
  [IsDomain (L ⊗[k] K)]

lemma flat_piece (e : R →ₐ[k] L) (he : Function.Surjective e) (hl : IsLocalHom e)
    (d : J → R) (hd : ∃ j, d j = 1) (n : ℕ) : Module.Flat R (Piece D d n) := by
  have hn : e ∘ d ≠ 0 := by
    obtain ⟨j,hj⟩ := hd
    intro h
    have hh : e (d j) = 0 := congrFun h j
    rw [hj, map_one] at hh
    exact one_ne_zero hh
  let a := finBasis k (D.A.V n)
  let b := finBasis k (D.B.V n)
  have mat : (LinearMap.toMatrix (Algebra.TensorProduct.basis R a)
        (Algebra.TensorProduct.basis R b) (equation D d n)).map e.toRingHom =
      LinearMap.toMatrix (Algebra.TensorProduct.basis L a) (Algebra.TensorProduct.basis L b)
        (equation D (e ∘ d) n) := by
    simp only [equation, map_sum, map_smul, LinearMap.toMatrix_baseChange]
    ext i j
    simp [Matrix.sum_apply, Matrix.smul_apply]
  obtain ⟨g,hg⟩ := lift_splitting e.toRingHom he (fun z => isUnit_of_map_unit e z)
    _ _ _ _ _ _ mat (pinj (extendSys D L) _ hn n)
  exact flat_coker _ g hg

lemma incidence : IncidenceFlat D := by
  intro R L _ _ _ _ _ e he hl d hd i
  exact flat_limit (R := R) (V := Piece D d) (step D d i) (flat_piece D e he hl d hd)

end Incidence

section Generation

/-- A quotient of a shifted finite sum of a coherent module is coherent.
Degree zero is immaterial to bounded generation. -/
lemma coherent_quotient {A B : Gr k I} (T : Type) [Fintype T]
    (G : ∀ n, (T → B.V n) →ₗ[k] A.V (n+1))
    (surj : ∀ n, Function.Surjective (G n))
    (comm : ∀ n i v, G (n+1) (fun t => B.X n i (v t)) = A.X (n+1) i (G n v))
    (h : B.Coherent) : A.Coherent := by
  intro U _ P hs
  let F : ∀ n, (U × T → B.V n) →ₗ[k] (U → A.V (n+1)) := fun n =>
    LinearMap.pi fun a => G n ∘ₗ LinearMap.pi fun t => LinearMap.proj (a,t)
  have commute (n i) (v : U × T → B.V n) :
      F (n+1) (fun t => B.X n i (v t)) = fun a => A.X (n+1) i (F n v a) := by
    funext a
    exact comm n i (fun t => v (a,t))
  let Q := fun n => (P (n+1)).comap (F n)
  have stable : ∀ n i v, v ∈ Q n → (fun t => B.X n i (v t)) ∈ Q (n+1) := by
    intro n i v hv
    change F (n+1) _ ∈ P (n+2)
    rw [commute]
    exact hs _ i _ hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (U × T) Q stable)
  refine eventually_atTop.mpr ⟨N+1, ?_⟩
  rintro (_|n) hn
  · omega
  have eq : (Q (n+1)).map (F (n+1)) = P (n+2) := by
    apply Submodule.map_comap_eq_of_surjective
    intro w
    choose v hv using fun a => surj (n+1) (w a)
    exact ⟨fun z => v z.1 z.2, funext hv⟩
  rw [← eq]
  refine (Submodule.map_mono (hN n (Nat.le_of_succ_le_succ hn))).trans ?_
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,v,hv,rfl⟩,rfl⟩
  exact ⟨i,F n v,hv,commute n i v⟩

variable {K : Type u} [Field K] [Algebra k K]
  (P : OMA.S_mo_312562.Projective k K I J)

omit [Fintype J] in
lemma coherent_twist (h : P.original.Coherent) : P.inverseTwist.Coherent := by
  refine coherent_quotient (A := P.inverseTwist) (B := P.original) (Fin P.count)
    (fun n => (P.products n).rangeRestrict) ?_ ?_ h
  · intro n w
    obtain ⟨v,hv⟩ := w.property
    exact ⟨v,Subtype.ext hv⟩
  · intro n i v
    apply Subtype.ext
    change (∑ t, P.y t • (P.x i • (v t).val)) =
      P.x i • ∑ t, P.y t • (v t).val
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _

end Generation

end Divisors
end

theorem OMA.solution : type_of% @OMA.S_mo_312562.main := by
  intro k K _ _ _ I J _ _ P h
  obtain ⟨n,hn⟩ := Divisors.uniform P.system (Divisors.coherent_twist P h) h
  exact ⟨Divisors.finite_sections P.system hn, Divisors.upper P.system hn,
    Divisors.incidence P.system⟩
