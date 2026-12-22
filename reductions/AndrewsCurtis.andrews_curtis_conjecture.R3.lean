import FormalConjectures.Wikipedia.AndrewsCurtis

-- Credit: @KOTATOYADA
/- Compress to at most half rank. No exact relators are required on the
discarded coordinates: discrepancies there may use all retained relators
and all their conjugates, with no length or multiplicity bound. -/
namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3
open AndrewsCurtis Function Relation Subgroup

/-- Search for a pivot block and a projection. The retained relators
normally generate downstairs, with no equivalence required downstairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : RelatorTuple n, NormallyGenerates r →
    ∃ (s : RelatorTuple n) (m : ℕ) (e : Fin m → Fin n)
      (p : FreeGroup (Fin n) →* FreeGroup (Fin m)),
      Equivalent r s ∧ 2*m ≤ n ∧ Injective e ∧
      (∀ i, p (FreeGroup.of (e i)) = FreeGroup.of i) ∧
      p.ker ≤ normalClosure (FreeGroup.of '' (Set.range e)ᶜ) ∧
      NormallyGenerates (fun i => p (s (e i))) ∧
      ∀ j ∉ Set.range e, (s j)⁻¹ * FreeGroup.of j ∈ normalClosure (Set.range (s ∘ e))

/-- Functoriality of AC under an injective placement of the slots and
a group homomorphism. Unused slots are arbitrary and remain fixed. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (e : Fin m → Fin n), Injective e →
    ∀ (f : FreeGroup (Fin m) →* FreeGroup (Fin n)) (u v : RelatorTuple m)
      (a b : RelatorTuple n), Equivalent u v →
      (∀ i, a (e i) = f (u i)) → (∀ i, b (e i) = f (v i)) →
      (∀ j ∉ Set.range e, a j = b j) → Equivalent a b

variable {n : ℕ}

private lemma changeOne (r : RelatorTuple n) (i : Fin n) (x : FreeGroup (Fin n))
    (h : (r i)⁻¹ * x ∈ normalClosure (r '' {j | j ≠ i})) :
    Equivalent r (update r i x) := by
  let t := fun a => update r i a
  have act : ∀ z ∈ normalClosure (r '' {j | j ≠ i}), ∀ a,
      Equivalent (t a) (t (a * z)) := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | one => intro a; rw [mul_one]; exact EqvGen.refl _
    | mul u v _ _ hu hv =>
      intro a
      rw [← mul_assoc]
      exact EqvGen.trans _ _ _ (hu a) (hv (a*u))
    | inv u _ hu =>
      intro a
      have hh := hu (a * u⁻¹)
      rw [inv_mul_cancel_right] at hh
      exact EqvGen.symm _ _ hh
    | mem z hz =>
      obtain ⟨_,⟨j,hj,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
      obtain ⟨w,rfl⟩ := isConj_iff.mp hc
      change j ≠ i at hj
      intro a
      let b := w * r j * w⁻¹
      have conj : ∀ d, Equivalent (t d) (update (t d) j b) := by
        intro d
        have step := Move.conjugate (t d) j w
        have eq : t d j = r j := update_of_ne hj _ _
        rw [eq] at step
        exact EqvGen.rel _ _ step
      have step := Move.multiply (update (t a) j b) i j (Ne.symm hj)
      have eq : update (t a) j b i = a := by simp [t,Ne.symm hj]
      rw [eq,update_self,update_comm hj] at step
      simp only [t,update_idem] at step
      exact EqvGen.trans _ _ _ (conj a)
        (EqvGen.trans _ _ _ (EqvGen.rel _ _ step) (EqvGen.symm _ _ (conj (a*b))))
  simpa [t] using act _ h (r i)

private lemma correct (r s : RelatorTuple n) (B : Set (Fin n))
    (fix : ∀ j ∈ B, r j = s j)
    (err : ∀ j ∉ B, (r j)⁻¹ * s j ∈ normalClosure (r '' B)) : Equivalent r s := by
  classical
  have aux : ∀ D : Finset (Fin n), ∃ t : RelatorTuple n, Equivalent r t ∧
      ∀ j, t j = if j ∈ D then s j else r j := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact ⟨r,EqvGen.refl _,by simp⟩
    | @insert i D hi ih =>
      obtain ⟨t,ht,ht'⟩ := ih
      have ti : t i = r i := by simp [ht',hi]
      have h : (t i)⁻¹ * s i ∈ normalClosure (t '' {j | j ≠ i}) := by
        rw [ti]
        by_cases bi : i ∈ B
        · rw [fix i bi,inv_mul_cancel]; exact one_mem _
        apply normalClosure_mono _ (err i bi)
        rintro _ ⟨j,hj,rfl⟩
        exact ⟨j,show j ≠ i from fun e => bi (e ▸ hj),by simp [ht',fix j hj]⟩
      refine ⟨_,EqvGen.trans _ _ _ ht (changeOne t i _ h),?_⟩
      intro j
      by_cases e : j = i
      · subst j; simp
      simp [e,ht']
  obtain ⟨t,ht,eq⟩ := aux Finset.univ
  rwa [show t = s by funext j; simpa using eq j] at ht

theorem main : H1 → H2 → type_of% @AndrewsCurtis.andrews_curtis_conjecture := by
  intro compress embed n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr
    by_cases hn : 0 < n
    · obtain ⟨s,m,e,p,rs,small,inj,pe,ker,ng,err⟩ := compress n hn r hr
      let f := FreeGroup.lift (fun i => FreeGroup.of (e i))
      have pf : p.comp f = MonoidHom.id _ := by
        ext i
        simp [f,pe]
      classical
      let a : RelatorTuple n := fun j => if j ∈ Set.range e then f (p (s j)) else FreeGroup.of j
      let t : RelatorTuple n := fun j => if j ∈ Set.range e then s j else FreeGroup.of j
      have st : Equivalent s t := by
        apply correct s t (Set.range e) (fun j hj => by simp only [t,if_pos hj])
        intro j hj
        simpa only [t,if_neg hj,Set.range_comp] using err j hj
      have ta : Equivalent t a := by
        apply correct t a (Set.range e)ᶜ (fun j hj => by simp only [t,a,if_neg (show j ∉ Set.range e from hj)])
        intro j hj
        have b : j ∈ Set.range e := by simpa using hj
        have im : t '' (Set.range e)ᶜ = FreeGroup.of '' (Set.range e)ᶜ :=
          Set.image_congr (fun z hz => by simp only [t,if_neg (show z ∉ Set.range e from hz)])
        rw [im]
        apply ker
        have eq : p (f (p (s j))) = p (s j) := DFunLike.congr_fun pf _
        simp only [MonoidHom.mem_ker,t,a,if_pos b,map_mul,map_inv,eq,inv_mul_cancel]
      refine EqvGen.trans _ _ _ rs (EqvGen.trans _ _ _ st (EqvGen.trans _ _ _ ta ?_))
      apply embed m n e inj f _ _ a _ (ih m (by omega) _ ng)
      · intro i; simp [a]
      · intro i; simp [standardRelators,f]
      · intro j hj; simp only [a,if_neg hj,standardRelators]
    have empty : IsEmpty (Fin n) := ⟨fun i => hn (Nat.zero_lt_of_lt i.isLt)⟩
    rw [show r = standardRelators n by funext i; exact isEmptyElim i]
    exact EqvGen.refl _

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3
