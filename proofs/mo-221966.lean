import OMAStatements.S_mo_221966
import Mathlib

namespace OMA.S_mo_221966
open MvPolynomial

lemma weak_mono {n N : ℕ} (w : Fin n → Fin N)
    (h : ∀ i k : Fin n, k.val = i.val + 1 → w i ≤ w k) :
    ∀ d (i j : Fin n), j.val = i.val + d → w i ≤ w j := by
  intro d
  induction d with
  | zero =>
    intro i j hij
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    intro i j hij
    have hlt : i.val + d < n := by omega
    exact le_trans (ih i ⟨i.val + d, hlt⟩ rfl) (h ⟨i.val + d, hlt⟩ j (by simp; omega))

lemma fill_empty_iff {n N : ℕ} (w : Fin n → Fin N) :
    IsRibbonFilling n N ∅ w ↔ ∀ i k : Fin n, k.val = i.val + 1 → w i ≤ w k := by
  simp [IsRibbonFilling]

lemma ofFn_getElem_aux {α : Type} (l : List α) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun i : Fin n => l[i.val]'(by rw [h]; exact i.2)) = l := by
  subst h
  exact List.ext_getElem (by simp) (by simp)

lemma ribbon_empty (n N : ℕ) : ribbon n N ∅ = hsymm (Fin N) ℤ n := by
  classical
  unfold ribbon hsymm
  refine Finset.sum_bij'
    (fun w _ => (⟨(List.ofFn w : Multiset (Fin N)), by simp⟩ : Sym (Fin N) n))
    (fun s _ => fun i : Fin n => (s.1.sort (· ≤ ·))[i.val]'(by
      rw [Multiset.length_sort, s.2]; exact i.2))
    ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_univ _
  · intro s _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [fill_empty_iff]
    intro i k hik
    have hp := Multiset.pairwise_sort s.1 (· ≤ ·)
    exact (List.pairwise_iff_getElem.mp hp) i.val k.val _ _ (by omega)
  · intro w hw
    rw [Finset.mem_filter, fill_empty_iff] at hw
    have hpw : (List.ofFn w).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact weak_mono w hw.2 (j - i) _ _ (by simp; omega)
    have key : Multiset.sort (↑(List.ofFn w) : Multiset (Fin N)) (· ≤ ·) = List.ofFn w := by
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ hpw
    funext i
    simp [key]
  · intro s _
    apply Subtype.ext
    simp only
    rw [ofFn_getElem_aux _ n (by rw [Multiset.length_sort, s.2])]
    exact Multiset.sort_eq s.1 _
  · intro w _
    simp [List.prod_ofFn]

lemma nextBd_eq_iff (n : ℕ) (T : Finset ℕ) (b c : ℕ) :
    nextBd n T b = c ↔ (c = n ∨ (c ∈ T ∧ b < c)) ∧ c ≤ n ∧ ∀ x ∈ T, b < x → c ≤ x := by
  unfold nextBd
  rw [Finset.min'_eq_iff]
  simp only [Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 n (Or.inl rfl), fun x hx hbx => h2 x (Or.inr ⟨hx, hbx⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rintro x (rfl | ⟨hx, hbx⟩)
    · exact h2
    · exact h3 x hx hbx

lemma hProd_empty (n N : ℕ) : hProd n N ∅ = hsymm (Fin N) ℤ n := by
  have : nextBd n ∅ 0 = n := by
    rw [nextBd_eq_iff]
    simp
  simp [hProd, blockLen, this]

lemma hProd_insert (m k N : ℕ) (T : Finset ℕ) (hT : ∀ x ∈ T, x < m) (hm : 0 < m) :
    hProd (m + k) N (insert m T) = hProd m N T * hsymm (Fin N) ℤ k := by
  unfold hProd
  have hnot : m ∉ insert 0 T := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, fun h => lt_irrefl _ (hT m h)⟩
  rw [Finset.insert_comm, Finset.prod_insert hnot, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro b hb
    have hb' : b < m := by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hm
      · exact hT b hb
    unfold blockLen
    have : nextBd (m + k) (insert m T) b = nextBd m T b := by
      rw [nextBd_eq_iff]
      obtain ⟨h1, h2, h3⟩ := (nextBd_eq_iff m T b _).mp rfl
      refine ⟨?_, by omega, ?_⟩
      · rcases h1 with h1 | ⟨h1, h1'⟩
        · right
          rw [h1]
          exact ⟨Finset.mem_insert_self _ _, hb'⟩
        · right
          exact ⟨Finset.mem_insert_of_mem h1, h1'⟩
      · intro x hx hbx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h2
        · exact h3 x hx hbx
    rw [this]
  · unfold blockLen
    have : nextBd (m + k) (insert m T) m = m + k := by
      rw [nextBd_eq_iff]
      refine ⟨Or.inl rfl, le_rfl, ?_⟩
      intro x hx hmx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have := hT x hx
        omega
    rw [this]
    simp

lemma append_lt {m k : ℕ} {α : Type} (u : Fin m → α) (v : Fin k → α) (i : Fin (m + k))
    (h : i.val < m) : Fin.append u v i = u ⟨i.val, h⟩ :=
  (congrArg (Fin.append u v) (show i = Fin.castAdd k ⟨i.val, h⟩ from Fin.ext rfl)).trans
    (Fin.append_left u v _)

lemma append_ge {m k : ℕ} {α : Type} (u : Fin m → α) (v : Fin k → α) (i : Fin (m + k))
    (h : m ≤ i.val) : Fin.append u v i = v ⟨i.val - m, by omega⟩ :=
  (congrArg (Fin.append u v) (show i = Fin.natAdd m ⟨i.val - m, by omega⟩ from
    Fin.ext (by simp; omega))).trans (Fin.append_right u v _)

lemma fill_append (m k N : ℕ) (D E : Finset ℕ) (hD : ∀ x ∈ D, x < m)
    (hE : ∀ x, x ≠ m → (x ∈ E ↔ x ∈ D)) (hm : 0 < m) (hk : 0 < k)
    (u : Fin m → Fin N) (v : Fin k → Fin N) :
    IsRibbonFilling (m + k) N E (Fin.append u v) ↔
      IsRibbonFilling m N D u ∧ IsRibbonFilling k N ∅ v ∧
        ((m ∈ E → v ⟨0, hk⟩ < u ⟨m - 1, by omega⟩) ∧
          (m ∉ E → u ⟨m - 1, by omega⟩ ≤ v ⟨0, hk⟩)) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have h := H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      have ei : Fin.append u v ⟨i.val, by omega⟩ = u i := append_lt u v ⟨i.val, by omega⟩ i.2
      have ej : Fin.append u v ⟨j.val, by omega⟩ = u j := append_lt u v ⟨j.val, by omega⟩ j.2
      rw [ei, ej] at h
      have hj : j.val ≠ m := by omega
      simp only [hE _ hj] at h
      exact h
    · intro i j hij
      have h := H ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩ (by simp; omega)
      have ei : Fin.append u v ⟨m + i.val, by omega⟩ = v i :=
        (append_ge u v ⟨m + i.val, by omega⟩ (by simp)).trans (congrArg v (Fin.ext (by simp)))
      have ej : Fin.append u v ⟨m + j.val, by omega⟩ = v j :=
        (append_ge u v ⟨m + j.val, by omega⟩ (by simp)).trans (congrArg v (Fin.ext (by simp)))
      rw [ei, ej] at h
      have hj : m + j.val ≠ m := by omega
      have hjD : m + j.val ∉ D := fun hh => by have := hD _ hh; omega
      simp only [hE _ hj] at h
      exact ⟨fun hh => absurd hh (Finset.notMem_empty _), fun _ => h.2 hjD⟩
    · have h := H ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (by simp; omega)
      have ei : Fin.append u v ⟨m - 1, by omega⟩ = u ⟨m - 1, by omega⟩ :=
        append_lt u v ⟨m - 1, by omega⟩ (by simp; omega)
      have ej : Fin.append u v ⟨m, by omega⟩ = v ⟨0, hk⟩ :=
        (append_ge u v ⟨m, by omega⟩ (by simp)).trans (congrArg v (Fin.ext (by simp)))
      rw [ei, ej] at h
      exact h
  · rintro ⟨Hu, Hv, Hj⟩ i j hij
    rcases lt_trichotomy j.val m with hlt | heq | hgt
    · rw [append_lt u v i (by omega), append_lt u v j hlt]
      have h := Hu ⟨i.val, by omega⟩ ⟨j.val, hlt⟩ hij
      have hj : j.val ≠ m := by omega
      rw [hE _ hj]
      exact h
    · rw [append_lt u v i (by omega), append_ge u v j (by omega)]
      have e1 : (⟨i.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
      have e2 : (⟨j.val - m, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by simp; omega)
      rw [e1, e2, heq]
      exact Hj
    · rw [append_ge u v i (by omega), append_ge u v j (by omega)]
      have h := Hv ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ (by simp; omega)
      have hj : j.val ≠ m := by omega
      have hjD : j.val ∉ D := fun hh => by have := hD _ hh; omega
      rw [hE _ hj]
      exact ⟨fun hh => absurd hh hjD, fun _ => h.2 (Finset.notMem_empty _)⟩

lemma ribbon_mul (m k N : ℕ) (D : Finset ℕ) (hD : ∀ x ∈ D, x < m) (hm : 0 < m) (hk : 0 < k) :
    ribbon (m + k) N D + ribbon (m + k) N (insert m D) = ribbon m N D * ribbon k N ∅ := by
  classical
  unfold ribbon
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, Finset.sum_mul_sum, ← (Fin.appendEquiv m k).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hprod : ∏ i, (X (Fin.append u v i) : MvPolynomial (Fin N) ℤ) =
      (∏ i, X (u i)) * ∏ i, X (v i) := by
    rw [Fin.prod_univ_add]
    simp
  have hmD : m ∉ D := fun h => lt_irrefl _ (hD m h)
  have h1 := fill_append m k N D D hD (fun x _ => Iff.rfl) hm hk u v
  have h2 := fill_append m k N D (insert m D) hD
    (fun x hx => by simp [hx]) hm hk u v
  have he : (Fin.appendEquiv m k) (u, v) = Fin.append u v := rfl
  rw [he, hprod]
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  by_cases hu : IsRibbonFilling m N D u
  · by_cases hv : IsRibbonFilling k N ∅ v
    · by_cases hc : u ⟨m - 1, by omega⟩ ≤ v ⟨0, hk⟩
      · simp [hu, hv, hc, hmD]
      · simp [hu, hv, hc, hmD, not_le.mp hc]
    · simp [hu, hv]
  · simp [hu]

end OMA.S_mo_221966

theorem OMA.solution : type_of% @OMA.S_mo_221966.main := by
  intro n N D
  revert n
  induction D using Finset.induction_on_max with
  | empty =>
    intro n _
    simp [OMA.S_mo_221966.ribbon_empty, OMA.S_mo_221966.hProd_empty]
  | insert a s hs ih =>
    intro n hD
    have ha : a ∈ Finset.Ioo 0 n := hD (Finset.mem_insert_self a s)
    rw [Finset.mem_Ioo] at ha
    obtain ⟨k, rfl⟩ : ∃ k, n = a + k := ⟨n - a, by omega⟩
    have hk : 0 < k := by omega
    have has : a ∉ s := fun h => lt_irrefl _ (hs a h)
    have hs1 : s ⊆ Finset.Ioo 0 (a + k) := (Finset.subset_insert a s).trans hD
    have hs2 : s ⊆ Finset.Ioo 0 a := by
      intro x hx
      have := hs1 hx
      rw [Finset.mem_Ioo] at this ⊢
      exact ⟨this.1, hs x hx⟩
    rw [Finset.sum_powerset_insert has]
    have e1 : ∑ T ∈ s.powerset, (-1 : MvPolynomial (Fin N) ℤ) ^ (insert a s \ T).card *
        OMA.S_mo_221966.hProd (a + k) N T = - OMA.S_mo_221966.ribbon (a + k) N s := by
      rw [ih (a + k) hs1, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.mem_powerset] at hT
      have h1 : insert a s \ T = insert a (s \ T) :=
        Finset.insert_sdiff_of_notMem _ (fun h => has (hT h))
      rw [h1, Finset.card_insert_of_notMem (by simp [has]), pow_succ]
      ring
    have e2 : ∑ T ∈ s.powerset, (-1 : MvPolynomial (Fin N) ℤ) ^ (insert a s \ insert a T).card *
        OMA.S_mo_221966.hProd (a + k) N (insert a T) = OMA.S_mo_221966.ribbon a N s * OMA.S_mo_221966.ribbon k N ∅ := by
      rw [ih a hs2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.mem_powerset] at hT
      have h1 : insert a s \ insert a T = s \ T := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx1 | hx1, hx2⟩
          · exact absurd (Or.inl hx1) hx2
          · exact ⟨hx1, fun h => hx2 (Or.inr h)⟩
        · rintro ⟨hx1, hx2⟩
          refine ⟨Or.inr hx1, ?_⟩
          rintro (rfl | h)
          · exact has hx1
          · exact hx2 h
      rw [h1, OMA.S_mo_221966.hProd_insert a k N T (fun x hx => hs x (hT hx)) ha.1, OMA.S_mo_221966.ribbon_empty]
      ring
    rw [e1, e2, ← OMA.S_mo_221966.ribbon_mul a k N s hs ha.1 hk]
    ring
