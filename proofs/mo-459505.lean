import OMAStatements.S_mo_459505

open OMA.S_mo_459505

namespace OMA.P_mo_459505

abbrev I := Fin 8
abbrev P := Equiv.Perm I
abbrev S := I → Bool

def tf (a i : I) : I :=
  ⟨((a.val / 4 + i.val / 4) % 2) * 4 + (a.val % 4 + i.val % 4) % 4, by omega⟩

def ti (a : I) : I :=
  ⟨(a.val / 4) * 4 + (4 - a.val % 4) % 4, by omega⟩

lemma tl : ∀ a i : I, tf (ti a) (tf a i) = i := by decide
lemma trr : ∀ a i : I, tf a (tf (ti a) i) = i := by decide

def tr (a : I) : P := ⟨tf a, tf (ti a), tl a, trr a⟩

def p : P :=
  ⟨![0,1,4,7,2,3,6,5], ![0,1,4,5,2,7,6,3], by decide, by decide⟩

lemma tr_one : tr 0 = 1 := by decide
lemma tr_mul : ∀ a b : I, tr a * tr b = tr (tf a b) := by decide
lemma tr_inv : ∀ a : I, (tr a)⁻¹ = tr (ti a) := by decide
lemma tr_trans : ∀ i j : I, tr (tf (ti i) j) i = j := by decide

def cj (p q : P) : P := p * q * p⁻¹

set_option maxHeartbeats 4000000 in
lemma p_good : ∀ a b : I, cj (cj p (tr a)) (tr b) =
    tr (cj (cj p (tr a)) (tr b) 0) := by decide

lemma p_bad : ∀ a : I, cj (cj p⁻¹ (tr 1)) (tr 1) ≠ tr a := by decide

noncomputable def sg (b : Bool) (z : ℂ) : ℂ := if b then -z else z

noncomputable def mon (q : P) (s : S) : GL8 where
  toFun v i := sg (s i) (v (q.symm i))
  invFun v i := sg (s (q i)) (v (q i))
  left_inv v := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases s (q i) <;> simp [sg]
  right_inv v := by
    funext i
    simp only [Equiv.apply_symm_apply]
    cases s i <;> simp [sg]
  map_add' v w := by
    funext i
    cases hs : s i <;> simp [sg, hs, add_comm]
  map_smul' c v := by
    funext i
    cases hs : s i <;> simp [sg, hs]

lemma mon_apply (q : P) (s : S) (v : Space) (i : I) :
    mon q s v i = sg (s i) (v (q.symm i)) := rfl

lemma mon_one : mon 1 (fun _ => false) = 1 := by
  ext v i
  rfl

lemma mon_mul (q r : P) (s t : S) :
    mon q s * mon r t = mon (q * r) (fun i => Bool.xor (s i) (t (q.symm i))) := by
  ext v i
  change sg (s i) (sg (t (q.symm i)) (v (r.symm (q.symm i)))) =
    sg (Bool.xor (s i) (t (q.symm i))) (v (r.symm (q.symm i)))
  cases s i <;> cases t (q.symm i) <;> simp [sg]

lemma mon_inv (q : P) (s : S) :
    (mon q s)⁻¹ = mon q⁻¹ (fun i => s (q i)) := by
  ext v i
  rfl

lemma mon_perm {q r : P} {s t : S} (h : mon q s = mon r t) : q = r := by
  suffices hq : q.symm = r.symm by
    exact congrArg Equiv.symm hq
  ext i
  by_contra hn
  have hn' : r.symm i ≠ q.symm i := fun h => hn (congrArg Fin.val h.symm)
  have hv := congrArg (fun g : GL8 => g (Pi.single (q.symm i) (1 : ℂ)) i) h
  change sg (s i) ((Pi.single (q.symm i) (1 : ℂ) : Space) (q.symm i)) =
    sg (t i) ((Pi.single (q.symm i) (1 : ℂ) : Space) (r.symm i)) at hv
  cases hs : s i <;> cases ht : t i <;> simp_all [sg, Pi.single_eq_of_ne hn']

noncomputable def H : Subgroup GL8 where
  carrier := {g | ∃ (a : I) (s : S), g = mon (tr a) s}
  one_mem' := ⟨0, fun _ => false, by rw [tr_one, mon_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a,s,rfl⟩ ⟨b,t,rfl⟩
    rw [mon_mul, tr_mul]
    exact ⟨_, _, rfl⟩
  inv_mem' := by
    rintro _ ⟨a,s,rfl⟩
    rw [mon_inv, tr_inv]
    exact ⟨_, _, rfl⟩

lemma hm (a : I) (s : S) : mon (tr a) s ∈ H := ⟨a,s,rfl⟩

lemma Hfin : Finite H := by
  apply Finite.of_surjective (fun x : I × S => (⟨mon (tr x.1) x.2, hm x.1 x.2⟩ : H))
  rintro ⟨g,a,s,rfl⟩
  exact ⟨(a,s),rfl⟩

lemma conj_mon (q r : P) (s t : S) :
    ∃ u : S, mon q s * mon r t * (mon q s)⁻¹ = mon (cj q r) u := by
  rw [mon_mul, mon_inv, mon_mul]
  exact ⟨_,rfl⟩

lemma lev1 (q : P) (s : S) (hq : ∀ a : I, ∃ b : I, cj q (tr a) = tr b) :
    mon q s ∈ level H 1 := by
  change ∀ h ∈ H, mon q s * h * (mon q s)⁻¹ ∈ H
  rintro _ ⟨a,t,rfl⟩
  obtain ⟨u,hu⟩ := conj_mon q (tr a) s t
  obtain ⟨b,hb⟩ := hq a
  rw [hu,hb]
  exact hm b u

lemma irreducible (M : Submodule ℂ Space)
    (hM : ∀ g ∈ H, ∀ v ∈ M, g v ∈ M) : M = ⊥ ∨ M = ⊤ := by
  classical
  by_cases h : M = ⊥
  · exact Or.inl h
  right
  rw [Submodule.eq_bot_iff] at h
  push_neg at h
  obtain ⟨v,hv,hv0⟩ := h
  obtain ⟨i,hi⟩ : ∃ i : I, v i ≠ 0 := by
    by_contra! hn
    exact hv0 (funext hn)
  have flip := hM (mon 1 (fun j => decide (j = i)))
    (by rw [← tr_one]; exact hm _ _) v hv
  have hd : Pi.single i (2 * v i) ∈ M := by
    have hh := M.sub_mem hv flip
    convert hh using 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [mon_apply, sg, two_mul, show (1 : P).symm i = i from rfl]
    · simp [mon_apply, sg, hj, Pi.single_eq_of_ne hj, show (1 : P).symm j = j from rfl]
  have hb : Pi.single i (1 : ℂ) ∈ M := by
    have hh := M.smul_mem ((2 * v i)⁻¹) hd
    convert hh using 1
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num) hi)]
    · simp [Pi.single_eq_of_ne hj, hj]
  have allb (j : I) : Pi.single j (1 : ℂ) ∈ M := by
    let a := tf (ti i) j
    have ha : tr a i = j := tr_trans i j
    have hh := hM (mon (tr a) (fun _ => false)) (hm a _) _ hb
    convert hh using 1
    funext k
    have he : (tr a).symm k = i ↔ k = j := by rw [← ha, Equiv.symm_apply_eq]
    simp [mon_apply, sg, Pi.single_apply, he]
  rw [Submodule.eq_top_iff']
  intro w
  rw [← Finset.univ_sum_single w]
  apply M.sum_mem
  intro j _
  convert M.smul_mem (w j) (allb j) using 1
  funext k
  by_cases hk : k = j <;> simp [Pi.single_apply, hk]

end OMA.P_mo_459505

open OMA.P_mo_459505

theorem OMA.solution : type_of% @OMA.S_mo_459505.main := by
  refine ⟨H, Hfin, irreducible, mon p (fun _ => false), ?_, ?_⟩
  · change ∀ h ∈ H, mon p (fun _ => false) * h * (mon p (fun _ => false))⁻¹ ∈ level H 1
    rintro _ ⟨a,t,rfl⟩
    obtain ⟨u,hu⟩ := conj_mon p (tr a) (fun _ => false) t
    rw [hu]
    exact lev1 _ _ fun b => ⟨_,p_good a b⟩
  · rw [mon_inv]
    intro h
    have h1 := h (mon (tr 1) (fun _ => false)) (hm 1 _)
    obtain ⟨u,hu⟩ := conj_mon p⁻¹ (tr 1) (fun _ => false) (fun _ => false)
    change mon p⁻¹ (fun _ => false) * mon (tr 1) (fun _ => false) *
      (mon p⁻¹ (fun _ => false))⁻¹ ∈ level H 1 at h1
    rw [hu] at h1
    have h2 := h1 (mon (tr 1) (fun _ => false)) (hm 1 _)
    obtain ⟨v,hv⟩ := conj_mon (cj p⁻¹ (tr 1)) (tr 1) u (fun _ => false)
    change mon (cj p⁻¹ (tr 1)) u * mon (tr 1) (fun _ => false) *
      (mon (cj p⁻¹ (tr 1)) u)⁻¹ ∈ H at h2
    rw [hv] at h2
    obtain ⟨a,s,hs⟩ := h2
    exact p_bad a (mon_perm hs)
