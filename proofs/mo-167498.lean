import OMAStatements.S_mo_167498
import Mathlib

open OMA.S_mo_167498

namespace OMA.P_mo_167498

open Polynomial

theorem listProd_eq {G : Type} [CommGroup G] : ∀ l : List G, listProd l = l.prod
  | [] => rfl
  | a :: l => by rw [listProd, listProd_eq l, List.prod_cons]

section P1
variable {V : Type} {K : V → Type} [∀ v, CommGroup (K v)] {U : ∀ v, UnitSubgroup (K v)}

theorem idele_ext : ∀ {x y : Idele K U}, (∀ v, x.val v = y.val v) → x = y
  | ⟨xv, _⟩, ⟨yv, _⟩, h => by
    have : xv = yv := funext h
    subst this; rfl

variable [DecidableEq V]

theorem emb_self (v : V) (a : K v) : (embedLocal (U := U) v a).val v = a := by
  simp [embedLocal]

theorem emb_ne {v w : V} (a : K v) (h : w ≠ v) : (embedLocal (U := U) v a).val w = 1 := by
  simp [embedLocal, h]

variable {G : Type} [CommGroup G]

def Good (ψ : ∀ v : V, K v → G) (x : Idele K U) (T : Finset V) : Prop :=
  ∀ v, v ∉ T → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1

theorem good_mono {ψ : ∀ v, K v → G} {x : Idele K U} {T T' : Finset V} (h : Good ψ x T)
    (hT : T ⊆ T') : Good ψ x T' :=
  fun v hv => h v (fun hm => hv (hT hm))

theorem good_indep {ψ : ∀ v, K v → G} {x : Idele K U} {T T' : Finset V}
    (h : Good ψ x T) (h' : Good ψ x T') :
    ∏ v ∈ T, ψ v (x.val v) = ∏ v ∈ T', ψ v (x.val v) := by
  have e1 : ∏ v ∈ T, ψ v (x.val v) = ∏ v ∈ T ∪ T', ψ v (x.val v) :=
    Finset.prod_subset Finset.subset_union_left (fun v _ hv => (h v hv).2 _ (h v hv).1)
  have e2 : ∏ v ∈ T', ψ v (x.val v) = ∏ v ∈ T ∪ T', ψ v (x.val v) :=
    Finset.prod_subset Finset.subset_union_right (fun v _ hv => (h' v hv).2 _ (h' v hv).1)
  rw [e1, e2]

theorem good_exists {ψ : ∀ v, K v → G} (hU : IsUnramifiedAE U ψ) (x : Idele K U) :
    ∃ T, Good ψ x T := by
  obtain ⟨S, hS⟩ := hU
  obtain ⟨Sx, hSx⟩ := x.fin_support
  refine ⟨(Sx ++ S).toFinset, fun v hv => ?_⟩
  simp only [List.mem_toFinset, List.mem_append, not_or] at hv
  exact ⟨hSx v hv.1, hS v hv.2⟩

open Classical in
noncomputable def glob (ψ : ∀ v : V, K v → G) (x : Idele K U) : G :=
  if h : ∃ T, Good ψ x T then ∏ v ∈ h.choose, ψ v (x.val v) else 1

theorem glob_eq {ψ : ∀ v, K v → G} {x : Idele K U} {T : Finset V} (h : Good ψ x T) :
    glob ψ x = ∏ v ∈ T, ψ v (x.val v) := by
  unfold glob
  rw [dif_pos ⟨T, h⟩]
  exact good_indep (Classical.choose_spec (⟨T, h⟩ : ∃ T, Good ψ x T)) h

variable {ψ : ∀ v, K v → G}

theorem glob_one (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) : glob ψ (ideleOne (U := U)) = 1 := by
  obtain ⟨T, hT⟩ := good_exists hU (ideleOne (U := U))
  rw [glob_eq hT]
  exact Finset.prod_eq_one (fun v _ => (hψ v).1)

theorem glob_mul (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) (x y : Idele K U) : glob ψ (ideleMul x y) = glob ψ x * glob ψ y := by
  obtain ⟨Tx, hx⟩ := good_exists hU x
  obtain ⟨Ty, hy⟩ := good_exists hU y
  have hxy : Good ψ (ideleMul x y) (Tx ∪ Ty) := by
    intro v hv
    have h1 := hx v (fun h => hv (Finset.mem_union_left _ h))
    have h2 := hy v (fun h => hv (Finset.mem_union_right _ h))
    exact ⟨(U v).mul_mem h1.1 h2.1, h1.2⟩
  rw [glob_eq hxy, glob_eq (good_mono hx Finset.subset_union_left),
    glob_eq (good_mono hy (Finset.subset_union_right (s₁ := Tx))), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun v _ => (hψ v).2 _ _)

theorem glob_emb (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) (v : V) (a : K v) : glob ψ (embedLocal (U := U) v a) = ψ v a := by
  obtain ⟨S, hS⟩ := hU
  have hg : Good ψ (embedLocal (U := U) v a) (insert v S.toFinset) := by
    intro w hw
    have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self _ _)
    have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem (List.mem_toFinset.2 h))
    rw [emb_ne a hwv]
    exact ⟨(U w).one_mem, hS w hwS⟩
  rw [glob_eq hg, Finset.prod_eq_single_of_mem v (Finset.mem_insert_self _ _), emb_self]
  intro w _ hw
  rw [emb_ne a hw]
  exact (hψ w).1

theorem glob_inv (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) (x : Idele K U) : glob ψ (ideleInv x) = (glob ψ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← glob_mul hψ hU]
  have : ideleMul (ideleInv x) x = ideleOne := idele_ext (fun v => inv_mul_cancel (x.val v))
  rw [this, glob_one hψ hU]

theorem glob_list (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) (S : List V) (x : Idele K U) (hS : S.Nodup)
    (hv : ∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) :
    glob ψ x = listProd (S.map (fun v => ψ v (x.val v))) := by
  have hg : Good ψ x S.toFinset := fun v hvS => hv v (fun h => hvS (List.mem_toFinset.2 h))
  rw [glob_eq hg, listProd_eq, List.prod_toFinset _ hS]

theorem uniq_aux (hψ : ∀ v, IsGroupHom (ψ v)) (ψK' : Idele K U → G)
    (hmul : ∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y)
    (hemb : ∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ v a)
    (hker : ∀ x : Idele K U, (∀ v, (U v).mem (x.val v) → ψ v (x.val v) = 1) →
      (∀ v, (U v).mem (x.val v)) → ψK' x = 1) (T : Finset V) :
    ∀ x : Idele K U, (∀ v, v ∉ T → (U v).mem (x.val v) ∧ ψ v (x.val v) = 1) →
      ψK' x = ∏ v ∈ T, ψ v (x.val v) := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx
    rw [Finset.prod_empty]
    exact hker x (fun v _ => (hx v (Finset.notMem_empty v)).2)
      (fun v => (hx v (Finset.notMem_empty v)).1)
  | insert w T hw ih =>
    intro x hx
    obtain ⟨x', hx'⟩ : ∃ x' : Idele K U, ∀ v, x'.val v = if v = w then 1 else x.val v := by
      refine ⟨ideleMul (embedLocal w (x.val w)⁻¹) x, fun v => ?_⟩
      show (embedLocal (U := U) w (x.val w)⁻¹).val v * x.val v = _
      by_cases hv : v = w
      · subst hv; rw [emb_self, if_pos rfl, inv_mul_cancel]
      · rw [emb_ne _ hv, if_neg hv, one_mul]
    have hdec : x = ideleMul (embedLocal w (x.val w)) x' := by
      apply idele_ext
      intro v
      show x.val v = (embedLocal (U := U) w (x.val w)).val v * x'.val v
      by_cases hv : v = w
      · subst hv; rw [emb_self, hx', if_pos rfl, mul_one]
      · rw [emb_ne _ hv, hx', if_neg hv, one_mul]
    have ih' := ih x' (fun v hv => by
      rw [hx']
      by_cases hvw : v = w
      · rw [if_pos hvw]; subst hvw; exact ⟨(U v).one_mem, (hψ v).1⟩
      · rw [if_neg hvw]
        exact hx v (fun h => by
          rcases Finset.mem_insert.1 h with h | h
          · exact hvw h
          · exact hv h))
    calc ψK' x = ψK' (ideleMul (embedLocal w (x.val w)) x') := by rw [← hdec]
      _ = ψ w (x.val w) * ∏ v ∈ T, ψ v (x'.val v) := by rw [hmul, hemb, ih']
      _ = ∏ v ∈ insert w T, ψ v (x.val v) := by
        rw [Finset.prod_insert hw]
        congr 1
        refine Finset.prod_congr rfl (fun v hv => ?_)
        have : v ≠ w := fun h => hw (h ▸ hv)
        rw [hx', if_neg this]

def ofList : List (Sigma K) → Idele K U
  | [] => ideleOne
  | p :: l => ideleMul (embedLocal p.1 p.2) (ofList l)

theorem glob_ofList (hψ : ∀ v, IsGroupHom (ψ v)) (hU : IsUnramifiedAE U ψ) : ∀ l : List (Sigma K),
    glob ψ (ofList (U := U) l) = listProd (l.map fun p => ψ p.1 p.2)
  | [] => glob_one hψ hU
  | p :: l => by
    rw [ofList, glob_mul hψ hU, glob_emb hψ hU, glob_ofList hψ hU l]
    rfl

end P1

section P4
variable {k : Type} [Field k] [DecidableEq k]

noncomputable def toP : List k → k[X]
  | [] => 0
  | a :: l => C a + X * toP l

theorem toP_add : ∀ p q : List k, toP (polyAdd p q) = toP p + toP q
  | [], q => by simp [polyAdd, toP]
  | a :: p, [] => by simp [polyAdd, toP]
  | a :: p, b :: q => by simp only [polyAdd, toP, toP_add p q, C_add]; ring

theorem toP_scale (c : k) : ∀ p : List k, toP (polyScale c p) = C c * toP p
  | [] => by simp [polyScale, toP]
  | a :: p => by simp only [polyScale, toP, toP_scale c p, C_mul]; ring

theorem toP_mul : ∀ p q : List k, toP (polyMul p q) = toP p * toP q
  | [], q => by simp [polyMul, toP]
  | a :: p, q => by
    simp only [polyMul, toP_add, toP_scale, toP, toP_mul p q, map_zero, zero_add]; ring

open Classical in
noncomputable def ofP (P : k[X]) : List k :=
  if P = 0 then [] else (List.range (P.natDegree + 1)).map P.coeff

theorem toP_map_range : ∀ (m : ℕ) (f : ℕ → k),
    toP ((List.range m).map f) = ∑ i ∈ Finset.range m, C (f i) * X ^ i
  | 0, f => by simp [toP]
  | m + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, toP, toP_map_range m,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp, pow_succ, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

theorem toP_ofP (P : k[X]) : toP (ofP P) = P := by
  unfold ofP
  split_ifs with h
  · simp [toP, h]
  · rw [toP_map_range]
    exact (as_sum_range_C_mul_X_pow P).symm

theorem trim_eq : ∀ l : List k, polyTrim l = ofP (toP l)
  | [] => by simp [polyTrim, ofP, toP]
  | a :: l => by
    have ih := trim_eq l
    show (if polyTrim l = [] ∧ a = 0 then [] else a :: polyTrim l) = _
    rw [ih]
    by_cases hP : toP l = 0
    · have e : ofP (toP l) = [] := by simp [ofP, hP]
      rw [e]
      by_cases ha : a = 0
      · simp [ha, toP, hP, ofP]
      · simp [ha, toP, hP, ofP]
    · have hne : ofP (toP l) ≠ [] := by simp [ofP, hP]
      rw [if_neg (fun h => hne h.1)]
      have hdeg : (toP (a :: l)).natDegree = (toP l).natDegree + 1 := by
        show (C a + X * toP l).natDegree = _
        rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_X_mul hP]
        simp
      have hQ : toP (a :: l) ≠ 0 := by
        intro h; rw [h] at hdeg; simp at hdeg
      simp only [ofP, if_neg hP, if_neg hQ]
      rw [hdeg]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [toP]
      · apply List.map_congr_left
        intro i _
        simp [toP, coeff_X_mul]

theorem toP_trim (l : List k) : toP (polyTrim l) = toP l := by rw [trim_eq, toP_ofP]

theorem trim_nil_iff (l : List k) : polyTrim l = [] ↔ toP l = 0 := by
  rw [trim_eq]; unfold ofP; split_ifs with h <;> simp [h]

theorem deg_eq (l : List k) : polyDeg l = (toP l).natDegree := by
  unfold polyDeg; rw [trim_eq]; unfold ofP; split_ifs with h <;> simp [h]

theorem lead_eq (l : List k) : polyLead l = (toP l).leadingCoeff := by
  unfold polyLead; rw [trim_eq]; unfold ofP
  split_ifs with h
  · simp [h]
  · rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    rfl

theorem monic_iff (l : List k) : polyIsMonic l ↔ (toP l).Monic := by
  unfold polyIsMonic
  rw [Ne, trim_nil_iff, lead_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h.ne_zero, h⟩

theorem irred_of (l : List k) (hI : Irreducible (toP l)) : polyIsIrred l := by
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [deg_eq]; exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hI)
  · have h : toP a * toP b = toP l := by rw [← toP_mul, ← toP_trim (polyMul a b), hab, toP_trim]
    rw [deg_eq, deg_eq]
    rcases hI.isUnit_or_isUnit h.symm with h | h
    · exact Or.inl (natDegree_eq_zero_of_isUnit h)
    · exact Or.inr (natDegree_eq_zero_of_isUnit h)

theorem toP_prod : ∀ ps : List (List k), toP (polyProd ps) = (ps.map toP).prod
  | [] => by simp [polyProd, toP]
  | p :: ps => by rw [polyProd, toP_mul, toP_prod ps, List.map_cons, List.prod_cons]

theorem prod_monic : ∀ ps : List (List k), (∀ p ∈ ps, polyIsMonic p) →
    (toP (polyProd ps)).Monic ∧ (toP (polyProd ps)).natDegree = natListSum (ps.map polyDeg)
  | [], _ => by simp [polyProd, toP, natListSum]
  | p :: ps, h => by
    have hp : (toP p).Monic := (monic_iff p).1 (h p (List.mem_cons_self ..))
    obtain ⟨h1, h2⟩ := prod_monic ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [polyProd, toP_mul]
    refine ⟨hp.mul h1, ?_⟩
    rw [hp.natDegree_mul h1, h2, List.map_cons, natListSum, deg_eq]

theorem deg_of_fact (f : List k) (c : k) (ps : List (List k)) (hc : c ≠ 0)
    (hps : ∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p)
    (h : polyTrim f = polyTrim (polyScale c (polyProd ps))) :
    polyDeg f = natListSum (ps.map polyDeg) := by
  have e : toP f = C c * toP (polyProd ps) := by
    rw [← toP_trim f, h, toP_trim, toP_scale]
  rw [deg_eq, e, natDegree_C_mul hc]
  exact (prod_monic ps (fun p hp => (hps p hp).1)).2

theorem fact_base (F : k[X]) (hd : F.natDegree = 0) (hF : F ≠ 0) :
    ∃ (c : k) (L : List k[X]), c ≠ 0 ∧ (∀ q ∈ L, q.Monic ∧ Irreducible q) ∧
      F = C c * L.prod := by
  refine ⟨F.coeff 0, [], fun h => hF ?_, by simp, ?_⟩
  · rw [eq_C_of_natDegree_eq_zero hd, h, C_0]
  · rw [List.prod_nil, mul_one]; exact eq_C_of_natDegree_eq_zero hd

theorem fact_exists (n : ℕ) : ∀ F : k[X], F.natDegree ≤ n → F ≠ 0 →
    ∃ (c : k) (L : List k[X]), c ≠ 0 ∧ (∀ q ∈ L, q.Monic ∧ Irreducible q) ∧
      F = C c * L.prod := by
  induction n with
  | zero => intro F hn hF; exact fact_base F (by omega) hF
  | succ n ih =>
    intro F hn hF
    by_cases hd : F.natDegree = 0
    · exact fact_base F hd hF
    · obtain ⟨g, hgm, hgi, F', rfl⟩ :=
        exists_monic_irreducible_factor F (not_isUnit_of_natDegree_pos F (Nat.pos_of_ne_zero hd))
      have hF' : F' ≠ 0 := right_ne_zero_of_mul hF
      have hg1 : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hgi)
      rw [hgm.natDegree_mul' hF'] at hn
      obtain ⟨c, L, hc, hL, hE⟩ := ih F' (by omega) hF'
      refine ⟨c, g :: L, hc, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hgm, hgi⟩
        · exact hL q hq
      · rw [List.prod_cons, hE]; ring

end P4

section P5

theorem zhat_ext {x y : ZHat} (h : ∀ m hm, x.val m hm = y.val m hm) : x = y := by
  cases x; cases y
  simp only [ZHat.mk.injEq]
  funext m hm
  exact h m hm

theorem idem (d : ℕ) (hd : 0 < d) :
    2 ^ (Nat.factorial d) * 2 ^ (Nat.factorial d) ≡ 2 ^ (Nat.factorial d) [MOD d] := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.1 hd)
  have hco : (2 ^ e).Coprime o := Nat.Coprime.pow_left e (Nat.coprime_two_left.2 ho)
  have ho0 : 0 < o := ho.pos
  have he : e ≤ Nat.factorial (2 ^ e * o) := by
    have h1 : e < 2 ^ e := Nat.lt_two_pow_self
    have h2 : 2 ^ e ≤ 2 ^ e * o := Nat.le_mul_of_pos_right _ ho0
    have h3 := Nat.self_le_factorial (2 ^ e * o)
    omega
  apply (Nat.modEq_and_modEq_iff_modEq_mul hco).1
  constructor
  · have hdv : 2 ^ e ∣ 2 ^ (Nat.factorial (2 ^ e * o)) := pow_dvd_pow 2 he
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdv _), Nat.mod_eq_zero_of_dvd hdv]
  · have hφ : Nat.totient o ∣ Nat.factorial (2 ^ e * o) := by
      apply Nat.dvd_factorial (Nat.totient_pos.2 ho0)
      exact le_trans (Nat.totient_le o) (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨t, ht⟩ := hφ
    have h1 : 2 ^ (Nat.factorial (2 ^ e * o)) ≡ 1 [MOD o] := by
      rw [ht, pow_mul]
      have := (Nat.ModEq.pow_totient (Nat.coprime_two_left.2 ho)).pow t
      simpa using this
    have := h1.mul h1
    rw [mul_one] at this
    exact this.trans h1.symm

theorem pow_idem (d : ℕ) (hd : 0 < d) : ∀ t : ℕ,
    (2 ^ (Nat.factorial d)) ^ (t + 1) ≡ 2 ^ (Nat.factorial d) [MOD d]
  | 0 => by rw [pow_one]
  | t + 1 => by
    rw [pow_succ]
    exact ((pow_idem d hd t).mul_right _).trans (idem d hd)

theorem zw_compat (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) :
    2 ^ (Nat.factorial m) % m % d = 2 ^ (Nat.factorial d) % d := by
  rw [Nat.mod_mod_of_dvd _ hdm]
  have hle : d ≤ m := Nat.le_of_dvd hm hdm
  obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial hle
  have ht0 : t ≠ 0 := by
    rintro rfl; simp at ht; exact Nat.factorial_ne_zero m ht
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  rw [ht, pow_mul]
  exact pow_idem d hd s

def zw : ZHat where
  val := fun m _ => 2 ^ (Nat.factorial m) % m
  lt_mod := fun m hm => Nat.mod_lt _ hm
  compat := fun d m hd hm hdm => zw_compat d m hd hm hdm

end P5

end OMA.P_mo_167498

open OMA.P_mo_167498 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_167498.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro V _ K _ U G _ ψ hψ hU
    refine ⟨glob ψ, ⟨glob_one hψ hU, glob_mul hψ hU, glob_inv hψ hU, glob_emb hψ hU,
      fun S x hS hv => glob_list hψ hU S x hS hv⟩, ?_⟩
    rintro ψK' ⟨_, hmul, hemb, hker⟩ x
    obtain ⟨T, hT⟩ := good_exists hU x
    rw [glob_eq hT]
    exact uniq_aux hψ ψK' hmul hemb hker T x (fun v hv => ⟨(hT v hv).1, (hT v hv).2 _ (hT v hv).1⟩)
  · -- Part 2
    intro V _ K _ U I sys ψ hψ hU hcomp hsurj
    let inst : ∀ i, CommGroup (sys.G i) := sys.instG
    have compat : ∀ {i j : I} (h : sys.le i j) (x : Idele K U),
        sys.proj h (glob (ψ j) x) = glob (ψ i) x := by
      intro i j h x
      obtain ⟨Ti, hi⟩ := good_exists (hU i) x
      obtain ⟨Tj, hj⟩ := good_exists (hU j) x
      rw [glob_eq (good_mono hj (Finset.subset_union_right (s₁ := Ti))),
        glob_eq (good_mono hi (Finset.subset_union_left (s₂ := Tj)))]
      let f : sys.G j →* sys.G i := MonoidHom.mk' (sys.proj h) (sys.proj_hom h).2
      have hf : sys.proj h = f := rfl
      rw [hf, map_prod]
      exact Finset.prod_congr rfl (fun v _ => hcomp h v _)
    refine ⟨fun x => ⟨fun i => glob (ψ i) x, fun h => compat h x⟩,
      fun i v a => glob_emb (hψ i) (hU i) v a, ?_⟩
    constructor
    · intro hd i g
      obtain ⟨lim, hlim⟩ := hsurj i g
      obtain ⟨h, ⟨x, rfl⟩, hx⟩ := hd lim i
      obtain ⟨T, hT⟩ := good_exists (hU i) x
      refine ⟨T.toList.map (fun v => (⟨v, x.val v⟩ : Sigma K)), ?_⟩
      rw [← hlim, ← hx]
      show _ = glob (ψ i) x
      rw [listProd_eq, List.map_map, glob_eq hT, ← Finset.prod_map_toList]
      rfl
    · intro hgen g i
      obtain ⟨l, hl⟩ := hgen i (g.val i)
      refine ⟨_, ⟨ofList l, rfl⟩, ?_⟩
      show glob (ψ i) (ofList l) = g.val i
      rw [← hl, glob_ofList (hψ i) (hU i)]
  · -- Part 3
    rintro V _ K _ U G _ Kg diag ψ ψK hψ hU ⟨_, hKmul, hKemb, _⟩ hdiag v₀ α αi x₀ hα hαi hl _ hne
    have hk : ∀ (v : V) (a : K v),
        (if v = v₀ then α (ψ v a) else ψ v a) = 1 ↔ ψ v a = 1 := by
      intro v a
      split_ifs
      · constructor
        · intro h; have := hl (ψ v a); rw [h, hαi.1] at this; exact this.symm
        · intro h; rw [h, hα.1]
      · exact Iff.rfl
    refine ⟨fun v a => if v = v₀ then α (ψ v a) else ψ v a,
      fun x => ψK x * (ψ v₀ (x.val v₀))⁻¹ * α (ψ v₀ (x.val v₀)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      constructor
      · show (if v = v₀ then α (ψ v 1) else ψ v 1) = 1
        rw [(hψ v).1]; split_ifs <;> simp [hα.1]
      · intro x y
        show (if v = v₀ then α (ψ v (x * y)) else ψ v (x * y)) =
          (if v = v₀ then α (ψ v x) else ψ v x) * (if v = v₀ then α (ψ v y) else ψ v y)
        rw [(hψ v).2]; split_ifs <;> simp [hα.2]
    · obtain ⟨S, hS⟩ := hU
      exact ⟨S, fun v hv u hu => (hk v u).2 (hS v hv u hu)⟩
    · exact hk
    · intro v
      exact ⟨fun h u hu => (hk v u).1 (h u hu), fun h u hu => (hk v u).2 (h u hu)⟩
    · intro v a
      show ψK (embedLocal v a) * (ψ v₀ ((embedLocal (U := U) v a).val v₀))⁻¹ *
        α (ψ v₀ ((embedLocal (U := U) v a).val v₀)) = if v = v₀ then α (ψ v a) else ψ v a
      by_cases hv : v = v₀
      · subst hv
        rw [emb_self, hKemb, if_pos rfl, mul_inv_cancel, one_mul]
      · rw [emb_ne a (fun h => hv h.symm), (hψ v₀).1, hα.1, inv_one, mul_one, mul_one, hKemb,
          if_neg hv]
    · intro x y
      show ψK (ideleMul x y) * (ψ v₀ (x.val v₀ * y.val v₀))⁻¹ * α (ψ v₀ (x.val v₀ * y.val v₀)) =
        (ψK x * (ψ v₀ (x.val v₀))⁻¹ * α (ψ v₀ (x.val v₀))) *
          (ψK y * (ψ v₀ (y.val v₀))⁻¹ * α (ψ v₀ (y.val v₀)))
      rw [hKmul, (hψ v₀).2, hα.2, mul_inv]
      ac_rfl
    · intro h0
      have h : ψK (diag x₀) * (ψ v₀ ((diag x₀).val v₀))⁻¹ * α (ψ v₀ ((diag x₀).val v₀)) = 1 := h0
      rw [hdiag x₀, one_mul, inv_mul_eq_one] at h
      exact hne h.symm
  · -- Part 4
    intro k _ _
    have hX : toP ([0, 1] : List k) = X := by simp [toP]
    have h1 : toP ([1] : List k) = 1 := by simp [toP]
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      have hF : toP f ≠ 0 := fun h => hf ((trim_nil_iff f).2 h)
      obtain ⟨c, L, hc, hL, hE⟩ := fact_exists _ (toP f) le_rfl hF
      have htr : polyTrim f = polyTrim (polyScale c (polyProd (L.map ofP))) := by
        rw [trim_eq, trim_eq, toP_scale, toP_prod, List.map_map]
        have : L.map (toP ∘ ofP) = L := by
          conv_rhs => rw [← List.map_id L]
          exact List.map_congr_left (fun q _ => toP_ofP q)
        rw [this, ← hE]
      have hps : ∀ p ∈ L.map ofP, polyIsMonic p ∧ polyIsIrred p := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        refine ⟨(monic_iff _).2 ?_, irred_of _ ?_⟩
        · rw [toP_ofP]; exact (hL q hq).1
        · rw [toP_ofP]; exact (hL q hq).2
      exact ⟨c, L.map ofP, hc, hps, htr, (deg_of_fact f c _ hc hps htr).symm⟩
    · intro f g cf cg psf psg hcf hcg hpf hpg hf hg
      have e1 := deg_of_fact f cf psf hcf hpf hf
      have e2 := deg_of_fact g cg psg hcg hpg hg
      rw [e1, e2]; ring
    · have hd1 : polyDeg ([0, 1] : List k) = 1 := by rw [deg_eq, hX, natDegree_X]
      have hd0 : polyDeg ([1] : List k) = 0 := by rw [deg_eq, h1, natDegree_one]
      refine ⟨(monic_iff _).2 (by rw [hX]; exact monic_X), irred_of _ (by rw [hX]; exact irreducible_X),
        hd1, ?_, ?_⟩
      · rw [hd1, hd0]; norm_num
      · intro m hm; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · -- Part 5
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      apply zhat_ext
      intro m hm
      show ((a + b) % (m : Int)).toNat = ((a % (m : Int)).toNat + (b % (m : Int)).toNat) % m
      have hm0 : (m : Int) ≠ 0 := by omega
      obtain ⟨n1, hn1⟩ : ∃ n : ℕ, a % (m : Int) = n :=
        ⟨_, (Int.toNat_of_nonneg (Int.emod_nonneg a hm0)).symm⟩
      obtain ⟨n2, hn2⟩ : ∃ n : ℕ, b % (m : Int) = n :=
        ⟨_, (Int.toNat_of_nonneg (Int.emod_nonneg b hm0)).symm⟩
      rw [Int.add_emod, hn1, hn2, Int.toNat_natCast, Int.toNat_natCast, ← Nat.cast_add,
        ← Int.natCast_emod, Int.toNat_natCast]
    · intro a b h
      have hv := congrArg (fun z : ZHat => z.val ((a - b).natAbs + 1) (Nat.succ_pos _)) h
      simp only [zToZHat] at hv
      have hm0 : (((a - b).natAbs + 1 : ℕ) : Int) ≠ 0 := by omega
      have e : a % (((a - b).natAbs + 1 : ℕ) : Int) = b % (((a - b).natAbs + 1 : ℕ) : Int) := by
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg a hm0)
        have h2 := Int.toNat_of_nonneg (Int.emod_nonneg b hm0)
        rw [← h1, ← h2, hv]
      have hd : (((a - b).natAbs + 1 : ℕ) : Int) ∣ a - b := Int.ModEq.dvd e.symm
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; omega)
      omega
    · intro x m hm
      refine ⟨(x.val m hm : Int), ?_⟩
      show (((x.val m hm : ℕ) : Int) % (m : Int)).toNat = x.val m hm
      rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (x.lt_mod m hm)]
    · refine ⟨zw, fun n h => ?_⟩
      have h3 := congrArg (fun z : ZHat => z.val 3 (by norm_num)) h
      simp only [zToZHat, zw] at h3
      have h3' : (n % 3).toNat = 1 := by
        rw [show ((3 : ℕ) : Int) = 3 from rfl] at h3
        rw [h3]; norm_num [Nat.factorial]
      have hpos : 0 < 2 ^ n.natAbs := by positivity
      have h2 := congrArg (fun z : ZHat => z.val (2 ^ n.natAbs) hpos) h
      simp only [zToZHat, zw] at h2
      have hz : 2 ^ (Nat.factorial (2 ^ n.natAbs)) % 2 ^ n.natAbs = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        apply pow_dvd_pow
        exact le_trans (Nat.lt_two_pow_self).le (Nat.self_le_factorial _)
      rw [hz] at h2
      have hm0 : ((2 ^ n.natAbs : ℕ) : Int) ≠ 0 := by positivity
      have hnn := Int.emod_nonneg n hm0
      have hmod : n % ((2 ^ n.natAbs : ℕ) : Int) = 0 := by omega
      have hd : ((2 ^ n.natAbs : ℕ) : Int) ∣ n := Int.dvd_of_emod_eq_zero hmod
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
        (by rw [Int.natAbs_natCast]; exact Nat.lt_two_pow_self)
      subst this
      simp at h3'
