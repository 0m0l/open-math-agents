import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R2.H2.R1.H1.R1 of step CernyConjecture.cerny_conjecture.R1.H1.R2.H2.R1.H1
-- Credit: @Sovexe

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1_H1_R1

open Finset

/- The first letter buys one unit of compression on each side.
Each additional unit earns n letters. The words witnessing progress
may be chosen afresh, so a jump can pay for several steps at once. -/

/-- Overlap: either improve one side, or align the image with the
collapsing set. For equal sizes the bridge has n-1 letters, plus any unused budget.
Each extra state on the collapsing side costs n letters. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∃ a : α, (Set.range fun q => M.step q a).ncard + 1 = Fintype.card σ) →
    let n := Fintype.card σ
    ∀ (i j : ℕ) (u v : List α) (S T : Finset σ) (z : σ),
      i + 2 < n → j + 2 < n →
      S.card + i + 1 = n → T.card = j + 2 →
      u.length ≤ 1 + i*n → v.length ≤ 1 + j*n →
      (∀ q, M.evalFrom q u ∈ S) → (∀ q ∈ T, M.evalFrom q v = z) →
      S.card ≤ T.card →
      (∃ (a : ℕ) (w : List α) (U : Finset σ),
        i < a ∧ U.card + a + 1 = n ∧ 0 < U.card ∧
        w.length ≤ 1 + a*n ∧ ∀ q, M.evalFrom q w ∈ U) ∨
      (∃ (b : ℕ) (w : List α) (U : Finset σ) (y : σ),
        j < b ∧ U.card = b + 2 ∧ w.length ≤ 1 + b*n ∧
        ∀ q ∈ U, M.evalFrom q w = y) ∨
      (∃ w : List α, w.length + (T.card - S.card)*n + 1 ≤ n + (1+i*n-u.length) + (1+j*n-v.length) ∧
        ∀ q ∈ S, M.evalFrom q w ∈ T)

/-- Gap: when the image is larger than the collapsing set, improve
at least one side within its own budget. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∃ a : α, (Set.range fun q => M.step q a).ncard + 1 = Fintype.card σ) →
    let n := Fintype.card σ
    ∀ (i j : ℕ) (u v : List α) (S T : Finset σ) (z : σ),
      i + 2 < n → j + 2 < n →
      S.card + i + 1 = n → T.card = j + 2 →
      u.length ≤ 1 + i*n → v.length ≤ 1 + j*n →
      (∀ q, M.evalFrom q u ∈ S) → (∀ q ∈ T, M.evalFrom q v = z) →
      T.card < S.card →
      (∃ (a : ℕ) (w : List α) (U : Finset σ),
        i < a ∧ U.card + a + 1 = n ∧ 0 < U.card ∧
        w.length ≤ 1 + a*n ∧ ∀ q, M.evalFrom q w ∈ U) ∨
      (∃ (b : ℕ) (w : List α) (U : Finset σ) (y : σ),
        j < b ∧ U.card = b + 2 ∧ w.length ≤ 1 + b*n ∧
        ∀ q ∈ U, M.evalFrom q w = y)

lemma near_reset_budget (n : ℕ) (hn : 4 ≤ n) : 1 + (n - 2)*n = (n - 1)^2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4+m-2 = m+2 by omega, show 4+m-1 = m+3 by omega]
  ring

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1.H1 := by
  classical
  intro overlap gap α σ inst M hn sync conn slow rank order nb euler defect
  let n := Fintype.card σ
  change 4 ≤ n at hn
  let F := fun i : ℕ => ∃ (u : List α) (S : Finset σ),
    S.card + i + 1 = n ∧ 0 < S.card ∧ u.length ≤ 1+i*n ∧ ∀ q, M.evalFrom q u ∈ S
  let B := fun j : ℕ => ∃ (v : List α) (T : Finset σ) (z : σ),
    T.card = j+2 ∧ v.length ≤ 1+j*n ∧ ∀ q ∈ T, M.evalFrom q v = z
  have witness := defect
  obtain ⟨a, _⟩ := witness
  have miss : ¬ Function.Surjective (fun q => M.step q a) :=
    fun h => nb a ⟨Finite.injective_iff_surjective.mpr h, h⟩
  have collide : ¬ Function.Injective (fun q => M.step q a) :=
    fun h => miss (Finite.injective_iff_surjective.mp h)
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨x, hx⟩ := miss
  have f0 : F 0 := by
    refine ⟨[a], univ.erase x, ?_, ?_, by simp, ?_⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ]; change n - 1 + 0 + 1 = n; omega
    · rw [card_erase_of_mem (mem_univ _), card_univ]; change 0 < n - 1; omega
    · intro q
      exact mem_erase.mpr ⟨hx q, mem_univ _⟩
  unfold Function.Injective at collide
  push Not at collide
  obtain ⟨y, z, he, ne⟩ := collide
  have b0 : B 0 := by
    refine ⟨[a], {y,z}, M.step z a, by simp [ne], by simp, ?_⟩
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact he
    · rfl
  let i := Nat.findGreatest F n
  let j := Nat.findGreatest B n
  have fi : F i := Nat.findGreatest_spec (Nat.zero_le n) f0
  have bj : B j := Nat.findGreatest_spec (Nat.zero_le n) b0
  obtain ⟨u,S,hs,pos,hu,into⟩ := fi
  obtain ⟨v,T,r,ht,hv,out⟩ := bj
  have cap : T.card ≤ n := card_le_univ T
  rw [← near_reset_budget _ hn]
  by_cases one : S.card = 1
  · obtain ⟨s, h⟩ := card_eq_one.mp one
    refine ⟨u, ⟨s, fun q => mem_singleton.mp (h ▸ into q : M.evalFrom q u ∈ ({s} : Finset σ))⟩, ?_⟩
    change u.length ≤ 1 + (n-2)*n
    exact hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  by_cases full : T.card = n
  · refine ⟨v, ⟨r, fun q => out q (by rw [eq_univ_of_card T full]; exact mem_univ _)⟩, ?_⟩
    change v.length ≤ 1 + (n-2)*n
    exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have noF (a : ℕ) (lt : i < a) (fa : F a) : False := by
    have bound : a ≤ n := by obtain ⟨_,_,h,_⟩ := fa; omega
    exact lt.not_ge (Nat.le_findGreatest bound fa)
  have noB (b : ℕ) (lt : j < b) (bb : B b) : False := by
    have bound : b ≤ n := by
      obtain ⟨_,U,_,h,_⟩ := bb
      have : U.card ≤ n := card_le_univ U
      omega
    exact lt.not_ge (Nat.le_findGreatest bound bb)
  rcases le_or_gt S.card T.card with le | gt
  · rcases overlap M hn sync conn slow rank order nb euler defect i j u v S T r
        (by change i+2<n; omega) (by change j+2<n; omega) hs ht hu hv into out le with
      ⟨a,w,U,l,h⟩ | ⟨b,w,U,s,l,h⟩ | ⟨w,hw,map⟩
    · exact (noF a l ⟨w,U,h⟩).elim
    · exact (noB b l ⟨w,U,s,h⟩).elim
    refine ⟨u ++ w ++ v, ⟨r, fun q => ?_⟩, ?_⟩
    · simp only [DFA.evalFrom, List.foldl_append]
      exact out _ (map _ (into q))
    · simp only [List.length_append]
      change u.length + w.length + v.length ≤ 1 + (n-2)*n
      change w.length + (T.card - S.card)*n + 1 ≤ n + (1+i*n-u.length) + (1+j*n-v.length) at hw
      have cost := congrArg (fun m : ℕ => m*n)
        (show i+j+1 = (n-2) + (T.card-S.card) by omega)
      simp only [Nat.add_mul, Nat.one_mul] at cost
      omega
  · rcases gap M hn sync conn slow rank order nb euler defect i j u v S T r
        (by change i+2<n; omega) (by change j+2<n; omega) hs ht hu hv into out gt with
      ⟨a,w,U,l,h⟩ | ⟨b,w,U,s,l,h⟩
    · exact (noF a l ⟨w,U,h⟩).elim
    · exact (noB b l ⟨w,U,s,h⟩).elim

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1_H1_R1
