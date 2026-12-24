import OMAStatements.S_mo_486827
import Mathlib
open OMA.S_mo_486827 Module
namespace OMA_Helpers
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {a w : I → ℕ} {L : ℕ}

lemma geom (h : dataOK a w L) : onlyVertex a ∧ covered a w L := by
  have ha (i : I) := (h.2 i).1
  have hw (i : I) := (h.2 i).2.1
  have der (x : I → ℂ) (i : I) :
      MvPolynomial.eval x (MvPolynomial.pderiv i (eqn a)) =
        (a i : ℂ) * x i ^ (a i - 1) := by
    simp [eqn, map_sum, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      ext1 i
      have e := hx.2 i
      rw [der] at e
      exact eq_zero_of_pow_eq_zero (Or.resolve_left (mul_eq_zero.mp e)
        (by exact_mod_cast (show a i ≠ 0 by have := ha i; omega)))
    · rintro rfl
      have hn (i : I) : a i ≠ 0 := by have := ha i; omega
      have hm (i : I) : a i - 1 ≠ 0 := by have := ha i; omega
      simp [eqn, hn, MvPolynomial.pderiv_X, hm]
  · intro y
    simp [eqn, ← pow_mul, fun i => (h.2 i).2.2]
  · intro x
    exact Classical.skolem.mp fun i => IsAlgClosed.exists_pow_nat_eq (x i) (hw i)
  · intro y z
    constructor
    · intro e
      refine ⟨fun i => if y i = 0 then 1 else z i / y i, ?_, ?_⟩
      · intro i
        dsimp only
        split
        · simp
        · rename_i hi
          rw [div_pow, e i, div_self (by rw [← e i]; exact pow_ne_zero _ hi)]
      · intro i
        dsimp only
        split
        · rename_i hi
          have t := e i
          rw [hi, zero_pow (hw i).ne'] at t
          simp [hi, eq_zero_of_pow_eq_zero t.symm]
        · exact (div_mul_cancel₀ _ (by assumption)).symm
    · rintro ⟨ξ, e, f⟩ i
      rw [f, mul_pow, e, one_mul]

def bad (w : I → ℕ) (L : ℕ) (c : Bool) : Set (ambient w L c) :=
  ⋃ i, {v | if c then v.val i ≤ 0 else (L : ℤ) ≤ v.val i}

lemma quot (w : I → ℕ) (L : ℕ) (c : Bool) :
    Nonempty (obstruction w L c ≃ₗ[ℂ] (↥((bad w L c)ᶜ : Set _) →₀ ℂ)) := by
  unfold obstruction relations
  rw [← Finsupp.supported_iUnion]
  refine ⟨(Submodule.quotientEquivOfIsCompl _ (Finsupp.supported ℂ ℂ (bad w L c)ᶜ)
    ?_).trans (Finsupp.supportedEquivFinsupp _)⟩
  change IsCompl (Finsupp.supported ℂ ℂ (bad w L c)) _
  refine ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.mpr ?_⟩
  rw [← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]

abbrev Good (w : I → ℕ) (L : ℕ) (c : Bool) :=
  ↥((bad w L c)ᶜ : Set (ambient w L c))

lemma bounds [Nontrivial I] (c : Bool) (v : Good w L c) (i : I) :
    0 < v.val.val i ∧ v.val.val i < (L : ℤ) := by
  have t := v.val.property
  have s : ∀ i, ¬ (if c then v.val.val i ≤ 0 else (L : ℤ) ≤ v.val.val i) :=
    fun i hi => v.property (Set.mem_iUnion.mpr ⟨i,hi⟩)
  cases c <;> simp only [ambient, Set.mem_ofPred_eq, Bool.false_eq_true, if_false, if_true, not_le] at s t
  · exact ⟨t.2.1 i, s i⟩
  obtain ⟨j,hj⟩ := exists_ne i
  have e := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun k => if i = k then v.val.val i else 0) (g := v.val.val)
    (by intro k _; split; next h => subst k; exact le_rfl
        exact (s k).le)
    ⟨j, Finset.mem_univ _, by simp [Ne.symm hj, s j]⟩
  simp at e
  exact ⟨s i, e.trans_le t.2⟩

lemma digitEquiv [Nontrivial I] (h : dataOK a w L) (c : Bool) :
    Nonempty (Good w L c ≃ ↥(digits a w L c)) := by
  let f (u : I → ℕ) (i : I) : ℤ := ↑(w i * u i)
  have sum (u : I → ℕ) : ∑ i, f u i = ↑(deg w u) := by simp [f,deg]
  have make (u : ↥(digits a w L c)) :
      ∃ v : Good w L c, v.val.val = f u := by
    have inv : invariant w (f u) := by
      intro i ζ e
      unfold f
      rw [zpow_natCast, pow_mul, e, one_pow]
    have hb (i : I) : 0 < f u i ∧ f u i < ↑L := by
      have t := u.property.1 i
      have p := (h.2 i).2
      unfold f
      exact_mod_cast And.intro (Nat.mul_pos p.1 t.1)
        ((Nat.mul_lt_mul_of_pos_left t.2 p.1).trans_eq p.2)
    have hu := u.property.2
    have mem : f u ∈ ambient w L c := by
      refine ⟨inv, ?_⟩
      rw [sum]
      cases c <;> simp at hu ⊢
      · exact ⟨fun i => (hb i).1, by exact_mod_cast hu⟩
      exact hu
    refine ⟨⟨⟨f u,mem⟩, ?_⟩, rfl⟩
    intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    change (if c then f u i ≤ 0 else (L : ℤ) ≤ f u i) at hi
    split at hi
    · exact (hb i).1.not_ge hi
    exact (hb i).2.not_ge hi
  choose g hg using make
  refine ⟨(Equiv.ofBijective g ⟨?_, ?_⟩).symm⟩
  · intro u v e
    have t := (hg u).symm.trans ((congrArg (fun x : Good w L c => x.val.val) e).trans (hg v))
    ext i
    exact Nat.eq_of_mul_eq_mul_left (h.2 i).2.1 (Int.ofNat_injective (congrFun t i))
  · intro v
    have get (i : I) : ∃ n : ℕ, v.val.val i = ↑(w i * n) := by
      have p := (h.2 i).2.1
      have r := Complex.isPrimitiveRoot_exp _ p.ne'
      obtain ⟨k,hk⟩ := (r.zpow_eq_one_iff_dvd _).mp (v.val.property.1 i _ r.pow_eq_one)
      have t := (bounds c v i).1
      rw [hk] at t
      have kp : 0 < k := pos_of_mul_pos_right t (by positivity)
      exact ⟨k.toNat, by rw [hk, Nat.cast_mul, Int.toNat_of_nonneg kp.le]⟩
    choose u hu using get
    have e : v.val.val = f u := funext hu
    have mem : u ∈ digits a w L c := by
      constructor
      · intro i
        have b := bounds c v i
        rw [hu, ← (h.2 i).2.2] at b
        norm_cast at b
        exact ⟨Nat.pos_of_mul_pos_left b.1, Nat.lt_of_mul_lt_mul_left b.2⟩
      · have t := v.val.property.2
        rw [e, sum] at t
        cases c <;> simp_all only [Bool.false_eq_true, if_false, if_true, Int.natCast_dvd_natCast,
          Int.ofNat_le]
    exact ⟨⟨u,mem⟩, Subtype.ext (Subtype.ext ((hg _).trans e.symm))⟩

abbrev D (a w : I → ℕ) (L : ℕ) (c : Bool) := ↥(digits a w L c)

lemma fin (a w : I → ℕ) (L : ℕ) (c : Bool) : Finite (D a w L c) :=
  Finite.of_injective (fun u i => (⟨u.val i, (u.property.1 i).2⟩ : Fin (a i)))
    (fun _ _ e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i)))

lemma calcD [Nontrivial I] (h : dataOK a w L) (c : Bool) :
    Nonempty (obstruction w L c ≃ₗ[ℂ] (D a w L c →₀ ℂ)) ∧
    Module.Finite ℂ (obstruction w L c) ∧
    finrank ℂ (obstruction w L c) = Nat.card (D a w L c) := by
  obtain ⟨e⟩ := quot w L c
  obtain ⟨f⟩ := digitEquiv h c
  let g := e.trans (Finsupp.domLCongr f)
  let := fin a w L c
  let := Fintype.ofFinite (D a w L c)
  exact ⟨⟨g⟩, Module.Finite.equiv g.symm, by simp [g.finrank_eq, finrank_finsupp, Nat.card_eq_fintype_card]⟩

lemma lower {u : I → ℕ} (b : box a u) : ∑ i, w i ≤ deg w u :=
  Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (b i).1

lemma zeroD (h : dataOK a w L) :
    Nat.card (D a w L true) = 0 ↔ L < ∑ i, w i := by
  let := fin a w L true
  simp only [Nat.card_eq_zero, not_infinite_iff_finite.mpr (fin a w L true), or_false]
  constructor
  · intro e
    by_contra! t
    exact e.false ⟨fun _ => 1, fun i => ⟨Nat.zero_lt_one, (h.2 i).1⟩, by simpa [deg] using t⟩
  · exact fun t => ⟨fun u => t.not_ge ((lower u.property.1).trans u.property.2)⟩

lemma same [Nontrivial I] (h : dataOK a w L) (t : I → ℕ) (M : ℕ)
    (k : dataOK a t M) (c : Bool) :
    Nonempty (obstruction w L c ≃ₗ[ℂ] obstruction t M c) := by
  obtain ⟨e⟩ := (calcD h c).1
  obtain ⟨f⟩ := (calcD k c).1
  have E : digits a w L c = digits a t M c := by
    ext u
    have eq : M * deg w u = L * deg t u := by
      unfold deg
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← (h.2 i).2.2, ← (k.2 i).2.2]
      ring
    simp only [digits, Set.mem_ofPred_eq]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      rw [← Nat.mul_dvd_mul_iff_left k.1, eq, mul_comm M L,
        Nat.mul_dvd_mul_iff_left h.1]
    simp only [if_true]
    rw [← mul_le_mul_iff_right₀ k.1, eq, mul_comm M L, mul_le_mul_iff_right₀ h.1]
  unfold D at e
  rw [E] at e
  exact ⟨e.trans f.symm⟩

variable {d g b : ℕ}

lemma realize {a w : Fin (d+1) → ℕ} (hd : 2 ≤ d) (h : dataOK a w L)
    (hg : Nat.card (D a w L true) = g) (hb : Nat.card (D a w L false) = b) :
    attainable d g b := by
  have : NeZero d := ⟨by omega⟩
  exact ⟨a,w,L,h,(geom h).1,(calcD h true).2.1,(calcD h false).2.1,
    (calcD h true).2.2.trans hg,(calcD h false).2.2.trans hb⟩

lemma necessary (hd : 2 ≤ d) (r : attainable d 0 b) (hb : b ≠ 0) :
    3 ≤ d ∧ (Odd d ∨ Even b) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a,w,L,h,_,_,_,hg,he⟩ := r
  rw [(calcD h true).2.2, zeroD h] at hg
  rw [(calcD h false).2.2] at he
  let T := D a w L false
  let : Finite T := fin _ _ _ _
  let := Fintype.ofFinite T
  have total (u : T) : deg w u + deg w (a - u.val) = (d+1)*L := by
    unfold deg
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin (d+1), L := Finset.sum_congr rfl fun i _ => by
        rw [Pi.sub_apply, ← Nat.left_distrib, Nat.add_sub_of_le (u.property.1 i).2.le,
          (h.2 i).2.2]
      _ = _ := by simp
  have dv (u : T) : L ∣ deg w u := u.property.2
  have comp (u : T) : a - u.val ∈ digits a w L false := by
    constructor
    · intro i
      have := u.property.1 i
      rw [Pi.sub_apply]
      omega
    · exact (Nat.dvd_add_right (dv u)).mp (by rw [total]; exact dvd_mul_left _ _)
  let f (u : T) : T := ⟨_,comp u⟩
  have high (u : T) : 2*L ≤ deg w u := by
    have e := hg.trans_le (lower u.property.1)
    obtain ⟨k,hk⟩ := dv u
    have : 2 ≤ k := by
      by_contra! hh
      interval_cases k <;> simp_all only [mul_zero, mul_one] <;> omega
    rw [hk, mul_comm L]
    exact Nat.mul_le_mul_right _ this
  constructor
  · have hn : Nonempty T := Nat.card_pos_iff.mp (show 0 < Nat.card T from he.symm ▸ Nat.pos_of_ne_zero hb) |>.1
    obtain ⟨u⟩ := hn
    have t : deg w u + deg w (f u) = (d+1)*L := total u
    have e : 4*L ≤ (d+1)*L := by rw [← t]; linarith [high u, high (f u)]
    exact Nat.le_of_mul_le_mul_right e h.1 |> fun h' => by omega
  · by_cases odd : Odd d
    · exact .inl odd
    right
    have free (u : T) : f u ≠ u := by
      intro e
      have t : deg w u + deg w (f u) = (d+1)*L := total u
      obtain ⟨k,hk⟩ := dv u
      rw [e,hk] at t
      have eq : 2*k = d+1 := Nat.eq_of_mul_eq_mul_right h.1 (by linarith)
      exact odd ⟨k-1, by omega⟩
    have inv (u : T) : f (f u) = u := by
      ext i
      change a i - (a i - u.val i) = _
      exact Nat.sub_sub_self (u.property.1 i).2.le
    have s : ∑ _u : T, (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun u _ => f u) (fun _ _ => by decide)
        (fun u _ _ => free u) (fun _ _ => Finset.mem_univ _) (fun u _ => inv u)
    rw [← he, Nat.card_eq_fintype_card, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at s
    exact s

def C (x : ℕ) (u : Fin d → ℕ) : Fin (d+1) → ℕ := Fin.cons x u

@[simp] lemma C0 (x : ℕ) (u : Fin d → ℕ) : C x u 0 = x := rfl
@[simp] lemma CS (x : ℕ) (u : Fin d → ℕ) (i : Fin d) : C x u i.succ = u i := by
  simp [C]

lemma boxC {x y : ℕ} {a u : Fin d → ℕ} :
    box (C x a) (C y u) ↔ (0 < y ∧ y < x) ∧ box a u := by
  simp [box, Fin.forall_fin_succ]

lemma degC (x y : ℕ) (w u : Fin d → ℕ) :
    deg (C x w) (C y u) = x*y + deg w u := by simp [deg, Fin.sum_univ_succ]

lemma count {S : Set (Fin (d+1) → ℕ)} (v : ℕ → Fin d → ℕ)
    (all : ∀ x u, C x u ∈ S → 0 < x ∧ x ≤ g ∧ u = v x)
    (make : ∀ x, 0 < x → x ≤ g → C x (v x) ∈ S) :
    Nat.card ↥S = g := by
  let f (i : Fin g) : ↥S := ⟨_, make (i.val+1) (by omega) i.isLt⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact Fin.ext (Nat.succ.inj (congrArg (fun z : ↥S => z.val 0) e))
    · rintro ⟨u,hu⟩
      have aux (x : ℕ) (t : Fin d → ℕ) (ht : C x t ∈ S) :
          ∃ i, (f i).val = C x t := by
        obtain ⟨p,q,r⟩ := all x t ht
        refine ⟨⟨x-1, by omega⟩, ?_⟩
        change C (x-1+1) (v (x-1+1)) = _
        rw [Nat.sub_add_cancel p,r]
      have e : C (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      obtain ⟨i,hi⟩ := aux _ _ (e.symm ▸ hu : C (u 0) (Fin.tail u) ∈ S)
      exact ⟨i,Subtype.ext (hi.trans e)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

lemma extend {a w : Fin d → ℕ} {P q : ℕ} (h : dataOK a w P) (hq : 2 ≤ q) :
    dataOK (C q a) (C P (fun i => q*w i)) (q*P) := by
  refine ⟨Nat.mul_pos (by omega) h.1, ?_⟩
  rw [Fin.forall_fin_succ]
  simp only [C0, CS]
  exact ⟨⟨hq,h.1,mul_comm _ _⟩,fun i => ⟨(h.2 i).1,Nat.mul_pos (by omega) (h.2 i).2.1,
    by rw [mul_assoc,(h.2 i).2.2]⟩⟩

lemma syl (hd : 2 ≤ d) :
    ∃ (a w : Fin d → ℕ) (P : ℕ), dataOK a w P ∧ 3 ≤ P ∧ (∑ i, w i) + 1 = P := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨![2,3],![3,2],6,by simp [dataOK, Fin.forall_fin_succ, Fin.sum_univ_succ]⟩
  | succ n _ ih =>
    obtain ⟨a,w,P,h,p,e⟩ := ih
    refine ⟨_,_,_,extend h (q := P+1) (by omega),by nlinarith,?_⟩
    simp only [Fin.sum_univ_succ, C0, CS, ← Finset.mul_sum]
    nlinarith

lemma scale (P q x : ℕ) (w u : Fin d → ℕ) :
    deg (C P (fun i => q*w i)) (C x u) = P*x + q*deg w u := by
  rw [degC]
  simp [deg,Finset.mul_sum,mul_assoc]

lemma genera {a w : Fin d → ℕ} {P q : ℕ} (h : dataOK a w P)
    (e : (∑ i, w i) + 1 = P) (lo : P*g ≤ q) (hi : q < P*(g+1)) (l : g < q) :
    Nat.card (D (C q a) (C P (fun i => q*w i)) (q*P) true) = g := by
  apply count (fun _ _ => 1)
  · intro x u hu
    obtain ⟨⟨xp,xq⟩,bu⟩ := boxC.mp hu.1
    have t : P*x + q*deg w u ≤ q*P := by rw [← scale]; exact hu.2
    have le := lower (w := w) bu
    have lt : deg w u < P := by
      by_contra! hh
      have := Nat.mul_pos h.1 xp
      nlinarith
    have eq : deg w u + 1 = P := by omega
    refine ⟨xp,?_,?_⟩
    · have : P*x < P*(g+1) := by nlinarith
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
    · funext i
      by_contra ne
      have bi := bu i
      have gt : w i < w i * u i := by
        simpa using Nat.mul_lt_mul_of_pos_left (show 1 < u i by omega) (h.2 i).2.1
      have strict : ∑ j, w j < deg w u := Finset.sum_lt_sum
        (fun j _ => Nat.le_mul_of_pos_right _ (bu j).1) ⟨i,Finset.mem_univ _,gt⟩
      omega
  · intro x xp xg
    refine ⟨boxC.mpr ⟨⟨xp,by omega⟩,fun i => ⟨Nat.zero_lt_one,(h.2 i).1⟩⟩, ?_⟩
    simp only [if_true,scale]
    have eq : deg w (fun _ => 1) + 1 = P := by simpa [deg] using e
    nlinarith [Nat.mul_le_mul_left P xg]

lemma genusZeroLink (hd : 2 ≤ d) (g : ℕ) : attainable d g 0 := by
  obtain ⟨a,w,P,h,p,e⟩ := syl hd
  let q := P*(g+1)-1
  have E : q+1 = P*(g+1) := Nat.sub_add_cancel (by nlinarith)
  have l : g < q := by nlinarith
  have ok := extend h (q := q) (by nlinarith)
  refine realize hd ok (genera h e (by nlinarith) (by omega) l) ?_
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨u,hu⟩
  have aux (x : ℕ) (t : Fin d → ℕ)
      (ht : C x t ∈ digits (C q a) (C P (fun i => q*w i)) (q*P) false) : False := by
    obtain ⟨⟨xp,xq⟩,_⟩ := boxC.mp ht.1
    have z : q ∣ deg (C P (fun i => q*w i)) (C x t) :=
      dvd_trans (dvd_mul_right q P) ht.2
    rw [scale] at z
    have dv := (Nat.dvd_add_left (dvd_mul_right q (deg w t))).mp z
    have dx : q ∣ x := by
      have k := dvd_mul_of_dvd_left dv (g+1)
      rw [mul_right_comm, ← E, add_mul, one_mul] at k
      exact (Nat.dvd_add_right (dvd_mul_right q x)).mp k
    exact xq.not_ge (Nat.le_of_dvd xp dx)
  apply aux (u 0) (Fin.tail u)
  unfold C
  rw [Fin.cons_self_tail]
  exact hu

lemma genusBoth (hd : 2 ≤ d) (hg : 0 < g) : ∃ b, 0 < b ∧ attainable d g b := by
  obtain ⟨a,w,P,h,p,e⟩ := syl hd
  let q := P*g
  have l : g < q := by unfold q; nlinarith
  have ok := extend h (q := q) (by omega)
  refine ⟨_, ?_, realize hd ok (genera h e le_rfl (by unfold q; nlinarith) l) rfl⟩
  let := fin (C q a) (C P (fun i => q*w i)) (q*P) false
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨C g (fun _ => 1),boxC.mpr ⟨⟨hg,l⟩, fun i => ⟨Nat.zero_lt_one,(h.2 i).1⟩⟩,?_⟩⟩, inferInstance⟩
  simp only [Bool.false_eq_true, if_false, scale]
  have eq : deg w (fun _ => 1) + 1 = P := by simpa [deg] using e
  apply dvd_of_eq
  change q*P = q + q*_
  rw [← eq, mul_add, mul_one, add_comm]

lemma links {n p q r : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 0 < r) (eq : r*q = 2*p)
    (unique : ∀ x, 0 < x → x < p →
      ∃! y : ℕ, (0 < y ∧ y < q) ∧ 2*p ∣ 2*x + (r*y + n*p)) :
    attainable (n+1) 0 (p-1) := by
  let a := C p (C q (fun _ : Fin n => 2))
  let w := C 2 (C r (fun _ : Fin n => p))
  have ok : dataOK a w (2*p) := by
    refine ⟨by omega,?_⟩
    simp [a,w,Fin.forall_fin_succ,hp,hq,hr,eq,mul_comm p 2,show 0 < p by omega]
  refine realize (by omega) ok ((zeroD ok).mpr ?_) ?_
  · simp [w,Fin.sum_univ_succ]
    nlinarith
  let y (x : ℕ) := if h : 0 < x ∧ x < p then (unique x h.1 h.2).choose else 0
  have spec (x : ℕ) (hx : 0 < x) (xp : x < p) :
      ((0 < y x ∧ y x < q) ∧ 2*p ∣ 2*x + (r*y x + n*p)) ∧
      ∀ z, ((0 < z ∧ z < q) ∧ 2*p ∣ 2*x + (r*z + n*p)) → z = y x := by
    unfold y
    rw [dif_pos (And.intro hx xp)]
    exact (unique x hx xp).choose_spec
  have weight (x z : ℕ) : deg w (C x (C z (fun _ => 1))) = 2*x + (r*z + n*p) := by
    unfold w
    rw [degC,degC]
    simp [deg]
  apply count (fun x => C (y x) (fun _ => 1))
  · intro x u hu
    obtain ⟨⟨hx,xp⟩,bu⟩ := boxC.mp hu.1
    refine ⟨hx,by omega,?_⟩
    have e : C (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
    rw [← e,boxC] at bu
    have t : Fin.tail u = fun _ => 1 := by
      funext i
      have hh : 0 < Fin.tail u i ∧ Fin.tail u i < 2 := bu.2 i
      omega
    have dv : 2*p ∣ deg w (C x u) := hu.2
    rw [← e,t,weight] at dv
    exact e.symm.trans (by rw [t,(spec x hx xp).2 _ ⟨bu.1,dv⟩])
  · intro x hx xp
    have lt : x < p := by omega
    obtain ⟨hy,dv⟩ := (spec x hx lt).1
    refine ⟨boxC.mpr ⟨⟨hx,lt⟩, boxC.mpr ⟨hy,fun _ => ⟨Nat.zero_lt_one, Nat.lt_succ_self 1⟩⟩⟩,?_⟩
    rw [weight]
    exact dv

lemma positiveLink (hd : 3 ≤ d) (hb : 0 < b) (par : Odd d ∨ Even b) :
    attainable d 0 b := by
  obtain _|n := d
  · omega
  let p := b+1
  have hp : 2 ≤ p := by omega
  by_cases hn : Even n
  · obtain ⟨k,hk⟩ := hn
    apply links (n := n) (p := p) (q := p) (r := 2) (by omega) hp hp (by decide) rfl
    intro x hx xp
    have iff (y : ℕ) : 2*p ∣ 2*x + (2*y + n*p) ↔ p ∣ x+y := by
      rw [← add_assoc, Nat.dvd_add_left (show 2*p ∣ n*p from ⟨k,by rw [hk]; ring⟩),
        ← mul_add, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    simp only [iff]
    refine ⟨p-x, ⟨⟨by omega,by omega⟩, by rw [Nat.add_sub_of_le xp.le]⟩, ?_⟩
    rintro y ⟨⟨hy,yp⟩,k',h⟩
    have : k' < 2 := by by_contra! h'; nlinarith
    interval_cases k' <;> simp at h <;> omega
  · have ev : Even b := par.resolve_left (by rintro ⟨k,hk⟩; exact hn ⟨k,by omega⟩)
    obtain ⟨m,hm⟩ := ev
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn
    apply links (n := n) (p := p) (q := 2*p) (r := 1) (by omega) hp (by omega)
      (by decide) (one_mul _)
    intro x hx xp
    have iff (y : ℕ) : 2*p ∣ 2*x + (1*y + n*p) ↔ 2*p ∣ 2*x+y+p := by
      rw [show 2*x + (1*y + n*p) = 2*x+y+p+2*p*k by rw [hk]; ring,
        Nat.dvd_add_left (dvd_mul_right _ _)]
    simp only [iff]
    have test (y : ℕ) (h : (0 < y ∧ y < 2*p) ∧ 2*p ∣ 2*x+y+p) :
        2*x+y = p ∨ 2*x+y = 3*p := by
      obtain ⟨⟨hy,yp⟩,j,hj⟩ := h
      have : j < 3 := by by_contra! h'; nlinarith
      interval_cases j <;> omega
    by_cases h : 2*x < p
    · refine ⟨p-2*x, ⟨⟨by omega,by omega⟩, ⟨1,by omega⟩⟩, fun y hy => ?_⟩
      have := test y hy
      omega
    · refine ⟨3*p-2*x, ⟨⟨by omega,by omega⟩, ⟨2,by omega⟩⟩, fun y hy => ?_⟩
      have := test y hy
      omega

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_486827.main := by
  refine ⟨?_,?_,?_⟩
  · intro J _ _ a w L h
    exact ⟨(geom h).1,(geom h).2,calcD h,by rw [(calcD h true).2.2]; exact zeroD h,same h⟩
  · intro d hd
    refine ⟨genusZeroLink hd 0,fun g hg => ⟨genusZeroLink hd g,genusBoth hd hg⟩, ?_⟩
    constructor
    · rintro ⟨b,hb,r⟩
      exact (necessary hd r hb.ne').1
    · intro h
      exact ⟨2,by decide,positiveLink h (by decide) (.inr even_two)⟩
  · intro d b hd
    constructor
    · intro r
      exact or_iff_not_imp_left.mpr (necessary hd r)
    · rintro (rfl | ⟨h,p⟩)
      · exact genusZeroLink hd 0
      by_cases e : b = 0
      · subst b
        exact genusZeroLink hd 0
      exact positiveLink h (Nat.pos_of_ne_zero e) p
