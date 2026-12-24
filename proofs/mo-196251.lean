import OMAStatements.S_mo_196251
-- Binary Fesenko group, following Barnea, Lynch, Schlage-Puchta and Vannacci
-- https://hexagonmath.org/2612.02007v1
open OMA.S_mo_196251
namespace OMA_Helpers
noncomputable section
open PowerSeries
open scoped PowerSeries.WithPiTopology
abbrev F := ZMod 2
abbrev R := PowerSeries F
open PowerSeries.WithPiTopology
def G := {a : R // constantCoeff a = 1}
instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace {a : R // constantCoeff a = 1})
instance : CompactSpace G := by
  let : CompactSpace R := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → F))
  exact isCompact_iff_compactSpace.mp (isClosed_eq (continuous_constantCoeff F)
    (continuous_const (y := 1))).isCompact
instance : T2Space G := inferInstanceAs (T2Space {a : R // constantCoeff a = 1})
instance : TotallyDisconnectedSpace G := by
  let : TotallyDisconnectedSpace R := inferInstanceAs (TotallyDisconnectedSpace ((Unit →₀ ℕ) → F))
  exact inferInstanceAs (TotallyDisconnectedSpace {a : R // constantCoeff a = 1})
def v (a : G) : R := a.val
lemma cv : Continuous v := continuous_subtype_val
@[simp] lemma vc (a : G) : constantCoeff (v a) = 1 := a.property
def t (a : G) : R := X * v a ^ 2
lemma ht (a : G) : HasSubst (t a) := by
  apply HasSubst.of_constantCoeff_zero
  change constantCoeff (t a) = 0
  simp [t]
lemma cs (a : G) (f : R) (n : ℕ) :
    coeff n (subst (t a) f) = ∑ m ∈ Finset.range (n+1), coeff m f * coeff n (t a ^ m) := by
  rw [coeff_subst' (ht a)]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra! h
  apply hm
  dsimp only
  rw [coeff_of_lt_order n, smul_zero]
  rw [order_pow, t, order_mul, order_X, nsmul_eq_mul]
  exact lt_of_lt_of_le (show (n : ℕ∞) < m by exact_mod_cast (show n < m by omega))
    (le_mul_of_one_le_right' (by simp))
instance : One G := ⟨⟨1, map_one _⟩⟩
instance : Mul G := ⟨fun a b => ⟨v b * subst (t b) (v a), by
  rw [map_mul, vc, ← coeff_zero_eq_constantCoeff, cs]
  simp [coeff_zero_eq_constantCoeff]⟩⟩
@[simp] lemma vo : v 1 = 1 := rfl
lemma vm (a b : G) : v (a*b) = v b * subst (t b) (v a) := rfl
lemma ve {a b : G} (h : v a = v b) : a = b := Subtype.ext h
instance mon : Monoid G where
  mul_one a := ve (by rw [vm, vo, one_mul, show t 1 = X by simp [t], X_subst])
  one_mul a := ve (by
    rw [vm, vo, show subst (t a) (1 : R) = 1 by rw [← coe_substAlgHom (R := F) (ht a), map_one], mul_one])
  mul_assoc a b c := by
    apply ve
    rw [vm, vm, vm, vm, subst_mul (ht c), mul_assoc,
      show subst (t c) (subst (t b) (v a)) = subst (subst (t c) (t b)) (v a) from
        congrFun (subst_comp_subst (R := F) (ht b) (ht c)) (v a)]
    congr 2
    rw [show t b = X * v b ^ 2 from rfl, show t (b*c) = X * v (b*c)^2 from rfl]
    rw [subst_mul (ht c), subst_X (ht c), subst_pow (ht c), vm, mul_pow, ← mul_assoc]
    rfl

instance cm : ContinuousMul G where
  continuous_mul := by
    apply Continuous.subtype_mk
    apply Continuous.mul (cv.comp continuous_snd)
    suffices h : Continuous (fun p : G × G => (subst (t p.2) (v p.1) : R)) from h
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (tendsto_iff_coeff_tendsto F _ _ _).mpr
    intro n
    simp only [cs]
    apply tendsto_finsetSum
    intro m _
    exact (((continuous_coeff F m).comp (cv.comp continuous_fst)).mul
      ((continuous_coeff F n).comp ((continuous_const.mul
        ((cv.comp continuous_snd).pow 2)).pow m))).continuousAt
instance : CharP R 2 := CharP.of_ringHom_of_ne_zero (C : F →+* R) 2 (by decide)
def D (a : G) (n : ℕ) := (v a - 1).order = n
lemma ord0 (a : G) : (v a).order = 0 := by
  apply (order_eq_nat (n := 0)).mpr
  simp [coeff_zero_eq_constantCoeff]
lemma dp {a : G} {n : ℕ} (h : D a n) : 0 < n := by
  by_contra! h'
  have := (order_eq_nat.mp h).1
  simp [Nat.eq_zero_of_le_zero h', coeff_zero_eq_constantCoeff] at this
lemma dex {a : G} (h : a ≠ 1) : ∃ n, D a n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (show (v a - 1).order ≠ ⊤ by
    exact fun e => h (ve (sub_eq_zero.mp (PowerSeries.order_eq_top.mp e))))
  exact ⟨n, hn.symm⟩
def E (a : G) (f : R) : R := subst (t a) f - f
def T (a : G) (m : ℕ) : R := X ^ m * (v a ^ (2*m) - 1)
lemma ec (a : G) (f : R) (n : ℕ) :
    coeff n (E a f) = ∑ m ∈ Finset.range (n+1), coeff m f * coeff n (T a m) := by
  have h := cs 1 f n
  rw [show t 1 = X by simp [t], X_subst] at h
  rw [E, map_sub, cs, h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [T, mul_sub, mul_one, map_sub, mul_sub, t, mul_pow, pow_mul]
lemma ot {a : G} {i : ℕ} (h : D a i) (k u : ℕ) (hu : Odd u) :
    (T a (2^k*u)).order = ↑(2^k*(u+2*i)) := by
  have e : (v a ^ u - 1).order = ↑i := by
    rw [← geom_sum_mul, order_mul, show (v a - 1).order = ↑i from h, ← zero_add (i : ℕ∞)]
    have z : (∑ j ∈ Finset.range u, v a ^ j).order = 0 := by
      apply (order_eq_nat (n := 0)).mpr
      obtain ⟨l,rfl⟩ := hu
      simp [coeff_zero_eq_constantCoeff, show (2 : F) = 0 by decide]
    rw [z, zero_add]
  rw [T, order_mul, order_pow, order_X,
    show 2*(2^k*u) = u*2^(k+1) by ring, pow_mul,
    ← one_pow (2^(k+1)) (M := R), ← sub_pow_char_pow, order_pow, e]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  ring
def Z (n : ℕ) (f : R) := ∀ j < n, coeff j f = 0
lemma zord {f : R} {n : ℕ} (h : Z n f) : (n : ℕ∞) ≤ f.order := by
  by_contra! e
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt e)
  rw [← hm] at e
  exact (order_eq_nat.mp hm.symm).1 (h m (by exact_mod_cast e))
lemma zmul {f : R} {n : ℕ} (h : Z n f) (a : G) : Z n (v a * f) := by
  intro j hj
  apply coeff_of_lt_order
  rw [order_mul, ord0, zero_add]
  exact lt_of_lt_of_le (by exact_mod_cast hj : (j : ℕ∞) < n) (zord h)
lemma eb {a : G} {i : ℕ} (h : D a i) (f : R) : Z (2*i+1) (E a f) := by
  intro j hj
  rw [ec]
  apply Finset.sum_eq_zero
  intro m _
  by_cases e : m = 0
  · simp [e,T]
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd e
  rw [coeff_of_lt_order j, mul_zero]
  rw [ot h k u hu]
  exact_mod_cast (show j < 2^k*(u+2*i) from lt_of_lt_of_le
    (by have := hu.pos; omega : j < u+2*i) (Nat.le_mul_of_pos_left _ (by positivity)))
lemma za {f g : R} {n : ℕ} (h : f.order = n) (e : Z (n+1) g) :
    (f + g).order = n := by
  rw [order_eq_nat] at *
  constructor
  · simpa [e n (by omega)] using h.1
  · intro j hj
    rw [map_add, e j (by omega), h.2 j hj, add_zero]
lemma vm' (a b : G) : v (a*b) = v b * v a + v b * E b (v a) := by
  rw [vm,E]; ring
lemma ds {a : G} {i : ℕ} (h : D a i) : D (a*a) (2*i) := by
  unfold D
  rw [vm', add_sub_right_comm, ← sq, show v a ^ 2 - 1 = (v a - 1)^2 by
    simpa using (sub_pow_char (v a) 1).symm]
  apply za _ (zmul (eb h _) _)
  rw [order_pow, show (v a - 1).order = ↑i from h]
  simp [nsmul_eq_mul]
lemma li (a : G) : ∃ b, b*a = 1 := by
  obtain ⟨x, ⟨b,rfl⟩, hx⟩ := exists_idempotent_in_compact_subsemigroup
    (fun r : G => continuous_id.mul continuous_const) (Set.range (fun b => b*a))
    (Set.range_nonempty _) (isCompact_range (continuous_id.mul continuous_const))
    (by rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩; exact ⟨b*a*c, mul_assoc _ _ _⟩)
  refine ⟨b, ?_⟩
  by_contra e
  obtain ⟨n,hn⟩ := dex e
  have hh := ds hn
  rw [hx] at hh
  have : 2*n = n := by exact_mod_cast (Eq.trans hh.symm hn : (↑(2*n) : ℕ∞) = ↑n)
  have := dp hn
  omega
instance : Inv G := ⟨fun a => (li a).choose⟩
instance grp : Group G := Group.ofLeftAxioms mul_assoc one_mul (fun a => (li a).choose_spec)
instance : IsTopologicalGroup G where
  continuous_inv := by
    let e : G × G ≃ G × G :=
      ⟨fun p => (p.1,p.2*p.1), fun p => (p.1,p.2*p.1⁻¹), by intro p; simp, by intro p; simp⟩
    let f := e.toHomeomorphOfContinuousClosed (continuous_fst.prodMk
      (continuous_snd.mul continuous_fst)) (Continuous.isClosedMap
        (continuous_fst.prodMk (continuous_snd.mul continuous_fst)))
    have h := continuous_snd.comp (f.symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : G))))
    )
    simpa [Function.comp_def, f, e] using h
lemma shift {b : G} {n : ℕ} (h : D b n) (a : G) :
    (v (a*b) - v a).order = n := by
  rw [vm', add_sub_right_comm, ← sub_one_mul]
  apply za
  · rw [order_mul,ord0,add_zero]; exact h
  exact fun j hj => zmul (eb h _) b j (by omega)
lemma rel {a b : G} {n : ℕ} (h : (v b - v a).order = n) : D (a⁻¹*b) n := by
  by_cases e : a⁻¹*b = 1
  · have := inv_mul_eq_one.mp e
    subst b
    simp at h
  obtain ⟨m,hm⟩ := dex e
  have he := shift hm a
  rw [mul_inv_cancel_left,h] at he
  exact Eq.trans hm he.symm
lemma adjust {a b : G} {n : ℕ} (h : D b n) :
    (∀ j < n, coeff j (v (a*b)) = coeff j (v a)) ∧ coeff n (v (a*b)) ≠ coeff n (v a) := by
  simpa [sub_eq_zero, and_comm] using order_eq_nat.mp (shift h a)
def S (H : Subgroup G) (n : ℕ) := ∃ a ∈ H, D a n
lemma clean {H : Subgroup G} {n : ℕ} (h : S H n) (N : ℕ) :
    ∃ a ∈ H, D a n ∧ ∀ j < N, n < j → S H j → coeff j (v a) = 0 := by
  induction N with
  | zero => obtain ⟨a,ha,hd⟩ := h; exact ⟨a,ha,hd,by simp⟩
  | succ N ih =>
    obtain ⟨a,ha,hd,hc⟩ := ih
    by_cases e : n < N ∧ S H N ∧ coeff N (v a) ≠ 0
    · obtain ⟨hn,⟨b,hb,db⟩,hne⟩ := e
      obtain ⟨he,hf⟩ := adjust (a := a) db
      refine ⟨a*b,H.mul_mem ha hb,order_eq_nat.mpr ⟨?_,?_⟩,?_⟩
      · rw [map_sub,he n hn,← map_sub]; exact (order_eq_nat.mp hd).1
      · intro j hj
        rw [map_sub,he j (by omega),← map_sub]; exact (order_eq_nat.mp hd).2 j hj
      · intro j hj nj sj
        by_cases eq : j = N
        · subst j
          exact (by decide : ∀ x y : F, x ≠ y → y ≠ 0 → x = 0) _ _ hf hne
        rw [he j (by omega),hc j (by omega) nj sj]
    refine ⟨a,ha,hd,?_⟩
    intro j hj nj sj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
    · exact hc j l nj sj
    · exact by_contra fun hh => e ⟨nj,sj,hh⟩
lemma uniq {k j u w : ℕ} (h : Odd u) (g : Odd w) (e : 2^k*u = 2^j*w) :
    k = j ∧ u = w := by
  rw [Nat.odd_iff] at h g
  induction k generalizing j with
  | zero => cases j <;> simp [pow_succ] at e <;> first | omega | ring_nf at e; omega
  | succ k ih =>
    cases j with
    | zero => rw [pow_succ, mul_right_comm] at e; simp at e; omega
    | succ j =>
      rw [pow_succ, pow_succ, mul_right_comm, mul_right_comm (2^j)] at e
      obtain ⟨rfl,rfl⟩ := ih (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) e)
      exact ⟨rfl,rfl⟩
lemma dn {a : G} {n : ℕ} (h : D a n) : coeff n (v a) ≠ 0 ∧
    ∀ j < n, j ≠ 0 → coeff j (v a) = 0 := by
  have hh := order_eq_nat.mp h
  constructor
  · simpa [coeff_one, (dp h).ne'] using hh.1
  intro j hj ne
  simpa [coeff_one, ne] using hh.2 j hj
lemma comm {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    {i k u : ℕ} (di : D a i) (du : D b (2^k*u)) (hu : Odd u) (hi : 2*i < u) :
    ∃ j w, Odd w ∧ coeff (2^j*w) (v b) ≠ 0 ∧ 2^k*u ≤ 2^j*w ∧
      2^j*(w+2*i) ≤ 2^k*(u+2*i) ∧ S H (2^j*(w+2*i)) := by
  classical
  have ex : ∃ n, ∃ j w : ℕ, Odd w ∧ coeff (2^j*w) (v b) ≠ 0 ∧ n = 2^j*(w+2*i) :=
    ⟨_,k,u,hu,(dn du).1,rfl⟩
  obtain ⟨j,w,hw,hc,he⟩ := Nat.find_spec ex
  have le := Nat.find_min' ex (show ∃ j w : ℕ, Odd w ∧ coeff (2^j*w) (v b) ≠ 0 ∧
    2^k*(u+2*i) = 2^j*(w+2*i) from ⟨k,u,hu,(dn du).1,rfl⟩)
  rw [he] at le
  refine ⟨j,w,hw,hc,le_of_not_gt (fun e => hc ((dn du).2 _ e
    (Nat.mul_ne_zero (by positivity) hw.pos.ne'))),le,?_⟩
  let N := 2^j*(w+2*i)
  have bd : 2^j*w < N := Nat.mul_lt_mul_of_pos_left (by have := dp di; omega) (by positivity)
  have aux (m n : ℕ) (hn : n ≤ N) (hm : m ≠ 2^j*w) :
      coeff m (v b) * coeff n (T a m) = 0 := by
    by_cases hz : coeff m (v b) = 0
    · rw [hz,zero_mul]
    by_cases em : m = 0
    · simp [em,T]
    obtain ⟨l,r,hr,rfl⟩ := Nat.exists_eq_two_pow_mul_odd em
    have ge : N ≤ 2^l*(r+2*i) := by
      unfold N; rw [← he]; exact Nat.find_min' ex ⟨l,r,hr,hz,rfl⟩
    have ne : N ≠ 2^l*(r+2*i) := by
      intro eq
      obtain ⟨ej,er⟩ := uniq (hw.add_even (even_two_mul i)) (hr.add_even (even_two_mul i)) eq
      rw [ej, Nat.add_right_cancel er] at hm
      contradiction
    rw [coeff_of_lt_order n, mul_zero]
    rw [ot di l r hr]
    exact_mod_cast lt_of_le_of_lt hn (lt_of_le_of_ne ge ne)
  have ee : (E a (v b)).order = N := by
    rw [order_eq_nat]
    constructor
    · rw [ec, Finset.sum_eq_single (2^j*w)]
      · exact mul_ne_zero hc (order_eq_nat.mp (ot di j w hw)).1
      · exact fun m _ hm => aux m N le_rfl hm
      · simp [Finset.mem_range, bd.le]
    intro n hn
    rw [ec]
    apply Finset.sum_eq_zero
    intro m _
    by_cases em : m = 2^j*w
    · subst m
      rw [coeff_of_lt_order n, mul_zero]
      rw [ot di j w hw]
      exact_mod_cast hn
    exact aux m n hn.le em
  refine ⟨(a*b)⁻¹*(b*a),H.mul_mem (H.inv_mem (H.mul_mem ha hb)) (H.mul_mem hb ha),rel ?_⟩
  rw [vm',vm',mul_comm (v b) (v a),add_sub_add_left_eq_sub,sub_eq_add_neg]
  apply za (by rw [order_mul,ord0,zero_add]; exact ee)
  intro n hn
  rw [map_neg, zmul (eb du _) b n, neg_zero]
  have lt : 2^k*(u+2*i) < 2*(2^k*u) := by
    rw [mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  omega
lemma up {H : Subgroup G} {j k u : ℕ} (h : S H (2^j*u)) (l : j ≤ k) :
    S H (2^k*u) := by
  induction l with
  | refl => exact h
  | step l ih =>
    obtain ⟨a,ha,da⟩ := ih
    rw [pow_succ', mul_assoc]
    exact ⟨a*a,H.mul_mem ha ha,ds da⟩
def Tail (H : Subgroup G) (q k r b : ℕ) :=
  ∀ u > b, u % q = r → S H (2^k*u)
lemma bound (H : Subgroup G) {q : ℕ} (hq : 0 < q) :
    ∃ B ≥ q, ∀ k u : ℕ, B < u → (∀ l : ℕ, S H (2^k*(u+(l+1)*q))) → S H (2^k*u) := by
  classical
  have aux (r : ℕ) : ∃ b, ∀ k c, Tail H q k r c → Tail H q k r b := by
    by_cases h : ∃ k, ∃ b, Tail H q k r b
    · obtain ⟨b,hb⟩ := Nat.find_spec h
      exact ⟨b,fun k c hc u hu he => up (hb u hu he) (Nat.find_min' h ⟨c,hc⟩)⟩
    exact ⟨0,fun k c hc => False.elim (h ⟨k,c,hc⟩)⟩
  choose b hb using aux
  refine ⟨q + (Finset.range q).sup b,Nat.le_add_right _ _,?_⟩
  intro k u hu hs
  have h : Tail H q k (u%q) u := by
    intro w hw he
    have e₁ := Nat.mod_add_div w q
    have e₂ := Nat.mod_add_div u q
    rw [he] at e₁
    have l : u/q < w/q := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      omega
    convert hs (w/q-u/q-1) using 3
    rw [show w/q-u/q-1+1 = w/q-u/q by omega, mul_comm, Nat.mul_sub]
    omega
  apply hb _ _ _ h u _ rfl
  have := Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.mod_lt u hq))
  omega
lemma advance {H K : Subgroup G} {a : G} {i B k u : ℕ}
    (di : D a i) (ha : a ∈ K) (sub : K ≤ H) (bi : 2*i ≤ B)
    (hu : Odd u) (bu : B < u) (su : S K (2^k*u))
    (prev : ∀ n < 2^k*(u+2*i), S H n → S K n)
    (back : ∀ j < k, ∀ w, Odd w → B < w → S H (2^j*(w+2*i)) → S H (2^j*w)) :
    S K (2^k*(u+2*i)) := by
  obtain ⟨b,hb,db,hc⟩ := clean su (2^k*(u+2*i))
  obtain ⟨j,w,hw,hn,le,lt,hs⟩ := comm ha hb di db hu (by omega)
  rcases le.eq_or_lt with e|e
  · obtain ⟨rfl,rfl⟩ := uniq hu hw e
    exact hs
  have jk : j < k := by
    by_contra! h
    have := Nat.mul_le_mul_right (2*i) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [mul_add,mul_add] at lt
    omega
  have uw : u < w := by
    by_contra! h
    exact e.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) jk.le) h)
  have bd := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (show w < w+2*i by have := dp di; omega) (by positivity : 0 < 2^j)) lt
  obtain ⟨x,hx,dx⟩ := hs
  exact False.elim (hn (hc _ bd e (prev _ bd (back j jk w hw (by omega) ⟨x,sub hx,dx⟩))))
lemma fg (H : Subgroup G) :
    ∃ s : Finset G, Subgroup.closure (s : Set G) ≤ H ∧
      ∀ n, S H n → S (Subgroup.closure (s : Set G)) n := by
  classical
  by_cases h : ∃ a ∈ H, a ≠ (1:G)
  case neg =>
    refine ⟨∅, (Subgroup.closure_le H).mpr (by simp),?_⟩
    rintro n ⟨a,ha,da⟩
    have e : a = 1 := by_contra fun ne => h ⟨a,ha,ne⟩
    simp [e,D] at da
  obtain ⟨a,ha,ne⟩ := h
  obtain ⟨i,di⟩ := dex ne
  obtain ⟨B,bi,hB⟩ := bound H (q := 2*i) (by have := dp di; omega)
  have back (k : ℕ) : ∀ u, Odd u → B < u → S H (2^k*(u+2*i)) → S H (2^k*u) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hu bu su
      apply hB k u bu
      intro l
      induction l with
      | zero => simpa
      | succ l hl =>
        rw [Nat.succ_mul, ← add_assoc]
        apply advance di ha le_rfl bi _ (by omega) hl (fun _ _ h => h) ih
        exact hu.add_even ((even_two_mul i).mul_left _)
  have pick (u : ℕ) : ∃ x ∈ H, ∀ k, S H (2^k*u) → ∃ j ≤ k, D x (2^j*u) := by
    by_cases h : ∃ k, S H (2^k*u)
    · obtain ⟨x,hx,dx⟩ := Nat.find_spec h
      exact ⟨x,hx,fun k hk => ⟨_,Nat.find_min' h hk,dx⟩⟩
    exact ⟨1,H.one_mem,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  choose x hx dx using pick
  let s := insert a ((Finset.range (B+2*i+1)).image x)
  let K := Subgroup.closure (s : Set G)
  have sub : K ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro y hy
    simp only [s,Finset.mem_coe,Finset.mem_insert,Finset.mem_image] at hy
    rcases hy with rfl|⟨u,_,rfl⟩
    · exact ha
    exact hx u
  refine ⟨s,sub,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro sn
    have pn : 0 < n := by obtain ⟨_,_,hd⟩ := sn; exact dp hd
    obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd pn.ne'
    by_cases l : u ≤ B+2*i
    · obtain ⟨j,hj,dj⟩ := dx u k sn
      exact up (H := K) ⟨x u,Subgroup.subset_closure (by
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
          (Finset.mem_range.mpr (by omega)))),dj⟩ hj
    have e : u-2*i+2*i = u := by omega
    have ho : Odd (u-2*i) := by rw [Nat.odd_iff] at hu ⊢; omega
    have sp := back k _ ho (by omega) (by rw [e]; exact sn)
    have sk := ih (2^k*(u-2*i)) (Nat.mul_lt_mul_of_pos_left
      (by have := dp di; omega) (by positivity)) sp
    have hk : a ∈ K := Subgroup.subset_closure (Finset.mem_insert_self _ _)
    simpa only [e] using advance di hk sub bi ho (by omega) sk
      (by rw [e]; exact ih) (fun j _ => back j)
open Filter Topology
lemma generate (H : Subgroup G) (hc : IsClosed (H : Set G)) : ∃ n, TopGen H n := by
  obtain ⟨s,sub,hs⟩ := fg H
  let K := Subgroup.closure (s : Set G)
  refine ⟨s.card,s,le_rfl,Set.Subset.antisymm (closure_minimal sub hc) ?_⟩
  intro a ha
  have ap (n : ℕ) : ∃ b ∈ K, ∀ j < n, coeff j (v b) = coeff j (v a) := by
    induction n with
    | zero => exact ⟨1,K.one_mem,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb,he⟩ := ih
      by_cases e : coeff n (v b) = coeff n (v a)
      · exact ⟨b,hb,fun j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
          · exact he _ l
          exact e⟩
      have sn : S H n := by
        refine ⟨a⁻¹*b,H.mul_mem (H.inv_mem ha) (sub hb),rel (order_eq_nat.mpr ⟨?_,?_⟩)⟩
        · rwa [map_sub,sub_ne_zero]
        intro j hj
        rw [map_sub,he j hj,sub_self]
      obtain ⟨c,hc,dc⟩ := hs n sn
      obtain ⟨l,r⟩ := adjust (a := b) dc
      refine ⟨b*c,K.mul_mem hb hc,?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact (l j h).trans (he j h)
      exact (by decide : ∀ x y z : F, x ≠ y → y ≠ z → x = z) _ _ _ r e
  choose b hb he using ap
  have ht : Tendsto b atTop (𝓝 a) := by
    apply tendsto_subtype_rng.mpr
    apply (tendsto_iff_coeff_tendsto F _ _ _).mpr
    intro j
    exact tendsto_atTop_of_eventually_const fun n (h : j < n) => he n j h
  exact mem_closure_of_tendsto ht (.of_forall hb)
def U (n : ℕ) (a : G) := Z n (v a - 1)
lemma linear {n : ℕ} {a b : G} (ha : U n a) (hb : U n b) (j : ℕ) (hj : j < 2*n) :
    coeff j (v (a*b) - 1) = coeff j (v a - 1) + coeff j (v b - 1) := by
  by_cases e : b = 1
  · simp [e]
  obtain ⟨i,hi⟩ := dex e
  have ni : n ≤ i := by
    have := zord hb
    rw [show (v b - 1).order = i from hi] at this
    exact_mod_cast this
  have hz : coeff j ((v b - 1)*(v a - 1)) = 0 := by
    apply coeff_of_lt_order
    rw [order_mul]
    exact lt_of_lt_of_le (by exact_mod_cast (show j < n+n by omega) :
      (j : ℕ∞) < ↑n + ↑n) (add_le_add (zord hb) (zord ha))
  rw [vm', show v b * v a + v b * E b (v a) - 1 =
    (v a - 1) + (v b - 1) + (v b - 1)*(v a - 1) + v b * E b (v a) by ring,
    map_add,map_add,hz,zmul (eb hi _) b j (by omega),add_zero,add_zero,map_add]
def L (n : ℕ) : Subgroup G where
  carrier := {a | U n a}
  one_mem' := by intro j _; simp
  mul_mem' := by
    intro a b ha hb j hj
    change U n a at ha
    change U n b at hb
    rw [linear ha hb j (by omega),ha j hj,hb j hj,add_zero]
  inv_mem' := by
    intro a ha j hj
    by_cases h : a⁻¹ = 1
    · simp [h]
    obtain ⟨i,di⟩ := dex h
    have hi := shift di a
    rw [mul_inv_cancel,vo] at hi
    have le : n ≤ i := by
      by_contra! e
      have hh := (order_eq_nat.mp hi).1
      change U n a at ha
      have he := ha i e
      rw [map_sub,sub_eq_zero] at he
      simp [he] at hh
    exact (order_eq_nat.mp di).2 j (by omega)
lemma lc (n : ℕ) : IsClosed (L n : Set G) := by
  have e : (L n : Set G) = ⋂ j : ℕ, ⋂ _ : j < n, {a : G | coeff j (v a - 1) = 0} := by
    ext a
    simp [L,U,Z]
  rw [e]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_coeff F j).comp (cv.sub continuous_const)) continuous_const
def P (n : ℕ) (a : G) (j : Fin n) : F := coeff (j.val+n) (v a - 1)
lemma padd {n : ℕ} {a b : G} (ha : a ∈ L n) (hb : b ∈ L n) :
    P n (a*b) = P n a + P n b := by
  funext j
  exact linear (n := n) ha hb _ (by omega)
lemma onto {n : ℕ} (hn : 0 < n) (y : Fin n → F) : ∃ a ∈ L n, P n a = y := by
  let f := PowerSeries.mk (fun j => if h : j < n then y ⟨j,h⟩ else 0)
  have hz : Z n (f * X^n) := by
    intro j hj
    apply coeff_of_lt_order
    rw [order_mul,order_pow,order_X,nsmul_eq_mul,mul_one]
    exact lt_of_lt_of_le (by exact_mod_cast hj : (j : ℕ∞) < ↑n) le_add_self
  let a : G := ⟨f * X^n + 1,by rw [map_add,← coeff_zero_eq_constantCoeff,hz 0 hn,zero_add,coeff_zero_eq_constantCoeff,map_one]⟩
  have he : v a - 1 = f * X^n := add_sub_cancel_right _ _
  refine ⟨a,show Z n (v a - 1) by rwa [he],?_⟩
  funext j
  simp [P,he,coeff_mul_X_pow,f,j.isLt]
lemma large {n m : ℕ} (hn : 0 < n) (h : TopGen (L n) m) : n ≤ m := by
  classical
  obtain ⟨s,hs,he⟩ := h
  let t := s.image (P n)
  let W := Submodule.span F (t : Set (Fin n → F))
  have po : P n 1 = 0 := by ext; simp [P]
  let K : Subgroup G := {
    carrier := {a | a ∈ L n ∧ P n a ∈ W}
    one_mem' := ⟨(L n).one_mem,by rw [po]; exact W.zero_mem⟩
    mul_mem' := by
      rintro a b ⟨ha,hwa⟩ ⟨hb,hwb⟩
      exact ⟨(L n).mul_mem ha hb,by rw [padd ha hb]; exact W.add_mem hwa hwb⟩
    inv_mem' := by
      rintro a ⟨ha,hwa⟩
      have hi := (L n).inv_mem ha
      have eq := padd hi ha
      rw [inv_mul_cancel,po] at eq
      exact ⟨hi,by rw [eq_neg_of_add_eq_zero_left eq.symm]; exact W.neg_mem hwa⟩ }
  have ck : IsClosed (K : Set G) := by
    have cp : Continuous (P n) := continuous_pi fun j =>
      (continuous_coeff F _).comp (cv.sub continuous_const)
    exact (lc n).inter ((Set.toFinite (W : Set (Fin n → F))).isClosed.preimage cp)
  have incl : Subgroup.closure (s : Set G) ≤ K := by
    apply (Subgroup.closure_le K).mpr
    intro a ha
    refine ⟨?_,Submodule.subset_span (Finset.mem_image_of_mem (P n) ha)⟩
    change a ∈ (L n : Set G)
    rw [← he]
    exact subset_closure (Subgroup.subset_closure ha)
  have htop : W = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨a,ha,rfl⟩ := onto hn y
    have hk : a ∈ K := closure_minimal incl ck (by rw [he]; exact ha)
    exact hk.2
  have le : Module.finrank F W ≤ t.card := by
    simpa using (finrank_span_le_card (R := F) (t : Set (Fin n → F)))
  rw [htop,finrank_top,Module.finrank_pi,Fintype.card_fin] at le
  exact le.trans (Finset.card_image_le.trans hs)
end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_196251.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, generate, ?_⟩
  rintro ⟨m,hm⟩
  exact Nat.not_succ_le_self m (large (Nat.succ_pos m) (hm _ (lc (m+1))))
