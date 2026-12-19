import OMAStatements.S_mo_236372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  set A : Abelianization G := Abelianization.of a with hAdef
  set B : Abelianization G := Abelianization.of b with hBdef
  have hA : A ^ 2 = 1 := by
    have : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
    rw [hAdef, ← map_pow, this, map_one]
  have hB : B ^ (2 ^ k) = 1 := by
    have : b ^ (2 ^ k) = 1 := hb ▸ pow_orderOf_eq_one b
    rw [hBdef, ← map_pow, this, map_one]
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; norm_num at hk
    · exact h
  have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H z => exact ⟨z, rfl⟩
  have htop : Subgroup.closure ({A, B} : Set (Abelianization G)) = ⊤ := by
    have h1 := MonoidHom.map_closure (Abelianization.of : G →* Abelianization G) ({a, b} : Set G)
    rw [hgen, Set.image_pair] at h1
    rw [← h1, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact hsurj
  have hmem : ∀ x : Abelianization G, x ∈ Subgroup.closure ({A, B} : Set (Abelianization G)) :=
    fun x => htop ▸ Subgroup.mem_top x
  constructor
  · let f : Subgroup.zpowers A × Subgroup.zpowers B →* Abelianization G :=
      (Subgroup.zpowers A).subtype.coprod (Subgroup.zpowers B).subtype
    have hfs : Function.Surjective f := by
      intro x
      have hx := hmem x
      rw [show ({A, B} : Set (Abelianization G)) = {A} ∪ {B} from rfl, Subgroup.closure_union,
        Subgroup.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [← Subgroup.zpowers_eq_closure] at hy hz
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    have hd := Subgroup.card_dvd_of_surjective f hfs
    rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers] at hd
    refine hd.trans ?_
    rw [pow_succ']
    exact mul_dvd_mul (orderOf_dvd_of_pow_eq_one hA) (orderOf_dvd_of_pow_eq_one hB)
  · intro x
    have hx := hmem x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hj, pow_succ', pow_mul, hA, one_pow]
      · exact hB
    | one => exact one_pow _
    | mul y z _ _ hy hz => rw [mul_pow, hy, hz, one_mul]
    | inv y _ hy => rw [inv_pow, hy, inv_one]
