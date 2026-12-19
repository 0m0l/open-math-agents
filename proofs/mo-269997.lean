import OMAStatements.S_mo_269997

/- Cosmin Pohoata (2017-05-17) suggested a negative answer in the source
question. The polynomial planar grid and the counting proof below are
independent of the additive construction mentioned there. -/
open Set Sym2 MvPolynomial

private theorem finite_test {V T : Type} [Fintype T] (D : T → MvPolynomial V ℝ) :
    ∃ z : V → ℝ, ∀ a b, eval z (D a) = eval z (D b) → D a = D b := by
  classical
  let f (a b : T) := if D a = D b then 1 else D a - D b
  let F := ∏ a : T, ∏ b : T, f a b
  have hn : F ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    by_cases h : D a = D b <;> simp [f, h, sub_ne_zero]
  obtain ⟨z, hz⟩ : ∃ z : V → ℝ, eval z F ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext (by simpa using h))
  refine ⟨z, fun a b h => ?_⟩
  by_contra hab
  simp only [F, map_prod] at hz
  have hf := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hz a (Finset.mem_univ _))
    b (Finset.mem_univ _)
  exact hf (by simp [f,hab,h])

private def dsq {A B R : Type} [CommRing R] (x : A → R) (y : B → R) (a b : A × B) : R :=
  (x a.1 ^ 2 - y a.2 ^ 2 - (x b.1 ^ 2 - y b.2 ^ 2))^2 +
    (2*x a.1*y a.2 - 2*x b.1*y b.2)^2

private def mark {A : Type} [DecidableEq A] (a i : A) : ℝ := if i = a then 1 else 0

private theorem large {A B : Type} [DecidableEq A] [DecidableEq B] (a b : A × B)
    (h : a ≠ b) : 4 ≤ dsq (mark a.1) (mark a.2) a b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  by_cases hi : k = i <;> by_cases hj : l = j <;> simp_all [dsq, mark] <;> norm_num

private theorem small {A B : Type} [DecidableEq A] [DecidableEq B] (a c d : A × B)
    (h : (c.1 ≠ a.1 ∧ d.1 ≠ a.1) ∨ (c.2 ≠ a.2 ∧ d.2 ≠ a.2)) :
    dsq (mark a.1) (mark a.2) c d ≤ 1 := by
  rcases h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · by_cases h : c.2 = a.2 <;> by_cases h' : d.2 = a.2 <;> norm_num [dsq, mark, hc, hd, h, h']
  · by_cases h : c.1 = a.1 <;> by_cases h' : d.1 = a.1 <;> norm_num [dsq, mark, hc, hd, h, h']

private theorem grid (A B : Type) [Fintype A] [Fintype B] :
    ∃ p : A × B → ℂ, Function.Injective p ∧
      (∀ a b c d : A × B, a ≠ b → c ≠ d → dist (p a) (p b) = dist (p c) (p d) →
        s(a.1,b.1) = s(c.1,d.1) ∧ s(a.2,b.2) = s(c.2,d.2)) ∧
      ∀ i j k l, dist (p (i,k)) (p (j,l)) = dist (p (i,l)) (p (j,k)) := by
  classical
  let D (e : (A × B) × (A × B)) : MvPolynomial (A ⊕ B) ℝ :=
    dsq (fun i => X (Sum.inl i)) (fun j => X (Sum.inr j)) e.1 e.2
  obtain ⟨z,hz⟩ := finite_test D
  let x := fun i => z (Sum.inl i)
  let y := fun j => z (Sum.inr j)
  let p (a : A × B) : ℂ := ⟨x a.1 ^ 2 - y a.2 ^ 2, 2*x a.1*y a.2⟩
  have ev (w : A ⊕ B → ℝ) (a b : A × B) :
      eval w (D (a,b)) = dsq (fun i => w (.inl i)) (fun j => w (.inr j)) a b := by
    simp [D,dsq]
  have sqdist (a b : A × B) : dist (p a) (p b) ^ 2 = dsq x y a b := by
    rw [Complex.dist_eq, Complex.sq_norm]
    simp [p, Complex.normSq_apply, dsq]
    ring
  have test (a b c d : A × B) (he : dist (p a) (p b) = dist (p c) (p d))
      (u : A → ℝ) (v : B → ℝ) : dsq u v a b = dsq u v c d := by
    have eqn : eval z (D (a,b)) = eval z (D (c,d)) := by
      rw [ev, ev]
      exact (sqdist a b).symm.trans ((congrArg (fun n : ℝ => n ^ 2) he).trans (sqdist c d))
    have hw := congrArg (eval (Sum.elim u v)) (hz _ _ eqn)
    simpa only [ev, Sum.elim_inl, Sum.elim_inr] using hw
  have hits (a b c d : A × B) (hne : a ≠ b) (he : dist (p a) (p b) = dist (p c) (p d)) :
      (a.1 = c.1 ∨ a.1 = d.1) ∧ (a.2 = c.2 ∨ a.2 = d.2) := by
    have H := large a b hne
    rw [test a b c d he] at H
    by_contra! h
    have S := small a c d (by tauto)
    linarith
  refine ⟨p, ?_, ?_, ?_⟩
  · intro a b h
    by_contra hn
    have T := test a b a a (by rw [h]) (mark a.1) (mark a.2)
    have H := large a b hn
    rw [T] at H
    norm_num [dsq] at H
  · intro a b c d hab hcd he
    have H1 := hits a b c d hab he
    have H2 := hits b a c d hab.symm ((dist_comm _ _).trans he)
    have H3 := hits c d a b hcd he.symm
    have H4 := hits d c a b hcd.symm ((dist_comm _ _).trans he.symm)
    simp only [Sym2.eq_iff]
    grind
  · intro i j k l
    have h : dsq x y (i,k) (j,l) = dsq x y (i,l) (j,k) := by dsimp [dsq]; ring
    rw [← sqdist, ← sqdist] at h
    nlinarith [dist_nonneg (x := p (i,k)) (y := p (j,l)),
      dist_nonneg (x := p (i,l)) (y := p (j,k))]

private theorem packing {m k : ℕ} (Q : Finset (Fin m × Fin k))
    (hr : ∀ i j a b, (i,a) ∈ Q → (i,b) ∈ Q → (j,a) ∈ Q → (j,b) ∈ Q → i = j ∨ a = b) :
    Q.card ≤ m + 2^k*k := by
  classical
  let row (i : Fin m) := Finset.univ.filter (fun a : Fin k => (i,a) ∈ Q)
  have mem (i a) : a ∈ row i ↔ (i,a) ∈ Q := by simp [row]
  let code (z : Q) : Fin m ⊕ (Finset (Fin k) × Fin k) :=
    if 1 < (row z.1.1).card then Sum.inr (row z.1.1, z.1.2) else Sum.inl z.1.1
  have hi : Function.Injective code := by
    rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ h
    change (if 1 < (row i).card then Sum.inr (row i,a) else Sum.inl i) =
      (if 1 < (row j).card then Sum.inr (row j,b) else Sum.inl j) at h
    by_cases hri : 1 < (row i).card <;> by_cases hrj : 1 < (row j).card <;>
      simp [hri,hrj] at h
    · obtain ⟨he, rfl⟩ := h
      obtain ⟨s,t,hs,ht,hst⟩ := Finset.one_lt_card_iff.mp hri
      have hij := (hr i j s t ((mem i s).mp hs) ((mem i t).mp ht)
        ((mem j s).mp (he ▸ hs)) ((mem j t).mp (he ▸ ht))).resolve_right hst
      subst j
      rfl
    · subst j
      by_contra hn
      apply hri
      refine Finset.one_lt_card_iff.mpr ⟨a,b,(mem i _).mpr ha,(mem i _).mpr hb,?_⟩
      rintro rfl
      exact hn rfl
  simpa using Fintype.card_le_of_injective code hi

open OMA.S_mo_269997

private theorem gridMultiplicity {A B : Type} [Fintype A] [Fintype B] (p : A × B → ℂ)
    (same : ∀ a b c d : A × B, a ≠ b → c ≠ d → dist (p a) (p b) = dist (p c) (p d) →
      s(a.1,b.1) = s(c.1,d.1) ∧ s(a.2,b.2) = s(c.2,d.2)) (r : ℝ) :
    (segmentsAt p r).ncard ≤ 5 := by
  classical
  by_cases h : (segmentsAt p r).Nonempty
  · obtain ⟨_,a,b,hab,he,rfl⟩ := h
    let cross := s((a.1,b.2),(b.1,a.2))
    have hsub : segmentsAt p r ⊆ {s(a,b), cross} := by
      rintro _ ⟨c,d,hcd,hf,rfl⟩
      obtain ⟨h1,h2⟩ := same c d a b hcd hab (hf.trans he.symm)
      rcases a with ⟨ai,aj⟩
      rcases b with ⟨bi,bj⟩
      rcases c with ⟨ci,cj⟩
      rcases d with ⟨di,dj⟩
      simp only [Sym2.eq_iff] at h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cross, Sym2.eq_iff, Prod.mk.injEq]
      grind
    calc
      _ ≤ ({s(a,b), cross} : Set (Sym2 (A × B))).ncard := Set.ncard_le_ncard hsub
      _ ≤ ({cross} : Set (Sym2 (A × B))).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 5 := by simp
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269997.main) := by
  classical
  rintro ⟨c,hc,N,H⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (2/c)
  have hck : 2 < c * (k : ℝ) := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hk
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    norm_num [this] at hck
  let m := N + 2^k*k + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hNm : N ≤ m*k := le_trans (by dsimp [m]; omega : N ≤ m) (Nat.le_mul_of_pos_right m hkpos)
  obtain ⟨p,hinj,hsame,hrect⟩ := grid (Fin m) (Fin k)
  obtain ⟨Q,hsize,hrain⟩ := H _ p hinj (by simpa using hNm) (gridMultiplicity p hsame)
  have hpack := packing Q (by
    intro i j a b hia hib hja hjb
    by_contra! h
    have eqn := hrain (i,a) hia (j,b) hjb (i,b) hib (j,a) hja
      (by simp [h.1]) (by simp [h.1]) (hrect i j a b)
    simp [Sym2.eq_iff, h.1, h.2] at eqn)
  have hsmall : Q.card ≤ 2*m := by dsimp [m] at *; omega
  have hsmall' : (Q.card : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hsmall
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hsize
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  nlinarith [mul_lt_mul_of_pos_right hck hm']
