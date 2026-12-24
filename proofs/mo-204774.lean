import OMAStatements.S_mo_204774

open OMA.S_mo_204774

private lemma memCs {𝕜 A : Type*} [NonUnitalRing A] [Field 𝕜] [Module 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {x : A} :
    x ∈ commutatorSubspace 𝕜 A ↔ ∃ n, IsCommutatorSum n x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => ∃ n, IsCommutatorSum n y) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a, b⟩, rfl⟩; exact ⟨1, fun _ => a, fun _ => b, by simp⟩
    · exact ⟨0, 0, 0, by simp [Ring.lie_def]⟩
    · rintro _ _ _ _ ⟨m, a, b, rfl⟩ ⟨n, c, d, rfl⟩
      exact ⟨m + n, Fin.append a c, Fin.append b d, by simp [Fin.sum_univ_add]⟩
    · rintro r _ _ ⟨n, a, b, rfl⟩
      refine ⟨n, fun j => r • a j, b, ?_⟩
      simp only [Ring.lie_def, Finset.smul_sum, smul_sub, smul_mul_assoc, mul_smul_comm]
  · rintro ⟨n, a, b, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(a j, b j), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_204774.main := by
  intro 𝕜 _ A _ _ _ _
  classical
  have pcs {n : ℕ} {x : ∀ i, A i} : IsCommutatorSum n x ↔ ∀ i, IsCommutatorSum n (x i) := by
    constructor
    · rintro ⟨a, b, rfl⟩ i; exact ⟨fun j => a j i, fun j => b j i, Fintype.sum_apply i fun j => ⁅a j, b j⁆⟩
    · intro h; choose a b hab using h; exact ⟨fun j i => a i j, fun j i => b i j, funext fun i => (hab i).trans (Fintype.sum_apply i fun j => ⁅fun i => a i j, fun i => b i j⁆).symm⟩
  have csurj : Function.Surjective (comparison 𝕜 A) := fun z => by
    choose x hx using fun i => (commutatorSubspace 𝕜 (A i)).mkQ_surjective (z i)
    exact ⟨(commutatorSubspace 𝕜 (∀ i, A i)).mkQ x, funext hx⟩
  have cz (x : ∀ i, A i) : comparison 𝕜 A ((commutatorSubspace 𝕜 (∀ i, A i)).mkQ x) = 0 ↔ ∀ i, x i ∈ commutatorSubspace 𝕜 (A i) :=
    funext_iff.trans (forall_congr' fun _ => Submodule.Quotient.mk_eq_zero _)
  have cinj : Function.Injective (comparison 𝕜 A) ↔ ∀ x : (∀ i, A i), (∀ i, x i ∈ commutatorSubspace 𝕜 (A i)) → x ∈ commutatorSubspace 𝕜 (∀ i, A i) :=
    ⟨fun h x hx => (Submodule.Quotient.mk_eq_zero _).mp (h (by rw [map_zero]; exact (cz x).mpr hx)),
     fun h => (injective_iff_map_eq_zero (comparison 𝕜 A)).mpr fun q hq => by
       obtain ⟨x, rfl⟩ := (commutatorSubspace 𝕜 (∀ i, A i)).mkQ_surjective q
       exact (Submodule.Quotient.mk_eq_zero _).mpr (h x ((cz x).mp hq))⟩
  rw [Function.Bijective, and_iff_left csurj, cinj]
  refine ⟨fun hinj => by_contra fun h => ?_, fun ⟨cutoff, bound, hbound⟩ x hx => ?_⟩
  · have hbad : ∀ s w : ℕ, ∃ i, s ≤ i ∧ ∃ x ∈ commutatorSubspace 𝕜 (A i), ¬ IsCommutatorSum w x := fun s w =>
      by_contra fun hn => h ⟨s, w, fun i hi x hx => by_contra fun hl => hn ⟨i, hi, x, hx, hl⟩⟩
    choose idx hi el hel hw using hbad
    let st : ℕ → ℕ := Nat.rec 0 fun w r => idx r w + 1
    let i n := idx (st n) n
    have hsi : StrictMono i := strictMono_nat_of_lt_succ fun n => Nat.lt_of_succ_le (hi (st (n + 1)) (n + 1))
    have hc (j : ℕ) : ∃ x : A j, x ∈ commutatorSubspace 𝕜 (A j) ∧ ∀ n, i n = j → ¬ IsCommutatorSum n x := by
      by_cases hj : ∃ n, i n = j
      · obtain ⟨n, rfl⟩ := hj; exact ⟨el (st n) n, hel (st n) n, fun m hm => by rw [hsi.injective hm]; exact hw (st n) n⟩
      · exact ⟨0, Submodule.zero_mem _, fun n hn => (hj ⟨n, hn⟩).elim⟩
    choose x hx hlen using hc
    obtain ⟨n, hn⟩ := memCs.mp (hinj x hx)
    exact hlen (i n) n rfl (pcs.mp hn (i n))
  · choose lens hlen using fun i => memCs.mp (hx i)
    refine memCs.mpr ⟨max bound ((Finset.range cutoff).sup lens), pcs.mpr fun i => ?_⟩
    have cmono {m n : ℕ} {y : A i} (h : m ≤ n) (hy : IsCommutatorSum m y) : IsCommutatorSum n y := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h; obtain ⟨a, b, rfl⟩ := hy
      exact ⟨Fin.append a 0, Fin.append b 0, by simp [Fin.sum_univ_add, Ring.lie_def]⟩
    by_cases hi : cutoff ≤ i
    · exact cmono (le_max_left _ _) (hbound i hi _ (hx i))
    · exact cmono ((Finset.le_sup (f := lens) (Finset.mem_range.mpr (Nat.lt_of_not_ge hi))).trans (le_max_right _ _)) (hlen i)
