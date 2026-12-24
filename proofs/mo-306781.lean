import OMAStatements.S_mo_306781
import Mathlib
-- Credit: @pankajarm

open Finset

def x135w6_emb {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + 1)) := s.map Fin.castSuccEmb

def x135w6_ins {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (x135w6_emb s)

def x135w6_ini (n k : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < k)

def x135w6_fin (n k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => i.val + 1 < k ∨ (0 < k ∧ i.val + 1 = n))

theorem x135w6_last_nm {n : ℕ} (s : Finset (Fin n)) : Fin.last n ∉ x135w6_emb s := by
  simp [x135w6_emb, Fin.castSucc_ne_last]

theorem x135w6_emb_inj {n : ℕ} : Function.Injective (x135w6_emb (n := n)) :=
  Finset.map_injective _

theorem x135w6_ins_inj {n : ℕ} : Function.Injective (x135w6_ins (n := n)) := by
  intro s t h
  have h2 := congrArg (fun u => u.erase (Fin.last n)) h
  simp only [x135w6_ins, Finset.erase_insert (x135w6_last_nm _)] at h2
  exact x135w6_emb_inj h2

theorem x135w6_emb_ne_ins {n : ℕ} (s t : Finset (Fin n)) : x135w6_emb s ≠ x135w6_ins t := by
  intro h
  have : Fin.last n ∈ x135w6_ins t := Finset.mem_insert_self _ _
  rw [← h] at this
  exact x135w6_last_nm _ this

theorem x135w6_card_emb {n : ℕ} (s : Finset (Fin n)) : (x135w6_emb s).card = s.card :=
  Finset.card_map _

theorem x135w6_card_ins {n : ℕ} (s : Finset (Fin n)) : (x135w6_ins s).card = s.card + 1 := by
  rw [x135w6_ins, Finset.card_insert_of_notMem (x135w6_last_nm _), x135w6_card_emb]

theorem x135w6_sd_emb {n : ℕ} (s t : Finset (Fin n)) :
    (x135w6_emb s \ x135w6_emb t).card = (s \ t).card := by
  rw [x135w6_emb, x135w6_emb, ← Finset.map_sdiff, Finset.card_map]

theorem x135w6_sd_ins {n : ℕ} (s t : Finset (Fin n)) :
    (x135w6_ins s \ x135w6_ins t).card = (s \ t).card := by
  suffices hh : x135w6_ins s \ x135w6_ins t = x135w6_emb s \ x135w6_emb t by
    rw [hh, x135w6_sd_emb]
  ext x
  simp only [x135w6_ins, Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (Or.inl h1) h2
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr h1, ?_⟩
    rintro (h | h)
    · subst h; exact x135w6_last_nm _ h1
    · exact h2 h

theorem x135w6_sd_symm {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card) :
    (s \ t).card = (t \ s).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at h2
  omega

theorem x135w6_split {n : ℕ} (s : Finset (Fin (n + 1))) :
    (Fin.last n ∉ s → s = x135w6_emb (univ.filter (fun i : Fin n => i.castSucc ∈ s))) ∧
    (Fin.last n ∈ s → s = x135w6_ins (univ.filter (fun i : Fin n => i.castSucc ∈ s))) := by
  constructor
  · intro h
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [x135w6_emb, h, Fin.castSucc_ne_last]
    · simp [x135w6_emb]
  · intro h
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [x135w6_ins, h]
    · simp [x135w6_ins, x135w6_emb, Fin.castSucc_ne_last]

theorem x135w6_head_eq (n k : ℕ) (hk : k ≤ n) : x135w6_emb (x135w6_ini n k) = x135w6_ini (n + 1) k := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [x135w6_emb, x135w6_ini, Fin.castSucc_ne_last]; omega
  · simp [x135w6_emb, x135w6_ini]

theorem x135w6_last_eq (n k : ℕ) (hk : 1 ≤ k) :
    x135w6_ins (x135w6_ini n (k - 1)) = x135w6_fin (n + 1) k := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [x135w6_ins, x135w6_fin]; omega
  · simp [x135w6_ins, x135w6_emb, x135w6_ini, x135w6_fin, Fin.castSucc_ne_last]
    omega

theorem x135w6_junc (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (x135w6_emb (x135w6_fin n k) \ x135w6_ins (x135w6_fin n (k - 1))).card = 1 := by
  rw [Finset.card_eq_one]
  by_cases h2 : 2 ≤ k
  · refine ⟨Fin.castSucc ⟨k - 2, by omega⟩, ?_⟩
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [x135w6_ins, Fin.ext_iff]; omega
    · simp [x135w6_ins, x135w6_emb, x135w6_fin]
      simp [Fin.ext_iff]
      omega
  · refine ⟨Fin.castSucc ⟨n - 1, by omega⟩, ?_⟩
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [x135w6_ins, Fin.ext_iff]; omega
    · simp [x135w6_ins, x135w6_emb, x135w6_fin]
      simp [Fin.ext_iff]
      omega

theorem x135w6_k0 (n : ℕ) : ∃ l : List (Finset (Fin n)), OMA.S_mo_306781.IsGrayCode n 0 l ∧
    l.head? = some (x135w6_ini n 0) ∧ l.getLast? = some (x135w6_fin n 0) := by
  refine ⟨[∅], ⟨by simp, fun s => ?_, by simp⟩, ?_, ?_⟩
  · simp [Finset.card_eq_zero]
  · simp [x135w6_ini]
  · simp [x135w6_fin]

theorem x135w6_gc : ∀ n k, k ≤ n → ∃ l : List (Finset (Fin n)),
    OMA.S_mo_306781.IsGrayCode n k l ∧ l.head? = some (x135w6_ini n k) ∧
      l.getLast? = some (x135w6_fin n k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact x135w6_k0 0
  | succ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact x135w6_k0 _
    rcases Nat.lt_or_ge n k with hkn | hkn
    · obtain rfl : k = n + 1 := by omega
      refine ⟨[univ], ⟨by simp, fun s => ?_, by simp⟩, ?_, ?_⟩
      · rw [List.mem_singleton, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
      · simp only [List.head?_cons, Option.some.injEq]
        ext x; simp [x135w6_ini]; have := x.isLt; omega
      · simp only [List.getLast?_singleton, Option.some.injEq]
        ext x; simp [x135w6_fin]; have := x.isLt; omega
    obtain ⟨l1, ⟨n1, m1, c1⟩, h1, e1⟩ := ih k hkn
    obtain ⟨l2, ⟨n2, m2, c2⟩, h2, e2⟩ := ih (k - 1) (by omega)
    refine ⟨l1.map x135w6_emb ++ (l2.map x135w6_ins).reverse, ⟨?_, fun s => ?_, ?_⟩, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨n1.map x135w6_emb_inj, List.nodup_reverse.mpr (n2.map x135w6_ins_inj), ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_reverse] at ha hb
      obtain ⟨a, -, rfl⟩ := ha
      obtain ⟨b, -, rfl⟩ := hb
      exact x135w6_emb_ne_ins a b
    · simp only [List.mem_append, List.mem_map, List.mem_reverse]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rw [x135w6_card_emb]; exact (m1 t).mp ht
        · rw [x135w6_card_ins, (m2 t).mp ht]; omega
      · intro hs
        by_cases hl : Fin.last n ∈ s
        · right
          have e := (x135w6_split s).2 hl
          refine ⟨_, (m2 _).mpr ?_, e.symm⟩
          have := x135w6_card_ins (univ.filter (fun i : Fin n => i.castSucc ∈ s))
          rw [← e] at this; omega
        · left
          have e := (x135w6_split s).1 hl
          refine ⟨_, (m1 _).mpr ?_, e.symm⟩
          have := x135w6_card_emb (univ.filter (fun i : Fin n => i.castSucc ∈ s))
          rw [← e] at this; omega
    · rw [List.isChain_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_map]
        exact c1.imp (fun a b h => by rw [x135w6_sd_emb]; exact h)
      · rw [List.isChain_reverse, List.isChain_map]
        refine c2.imp_of_mem_imp (fun a b ha hb h => ?_)
        rw [x135w6_sd_ins, x135w6_sd_symm b a (by rw [(m2 a).mp ha, (m2 b).mp hb]), h]
      · intro x hx y hy
        rw [List.getLast?_map, e1] at hx
        rw [List.head?_reverse, List.getLast?_map, e2] at hy
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact x135w6_junc n k hk0 hkn
    · rw [List.head?_append, List.head?_map, h1]
      simp [x135w6_head_eq n k hkn]
    · rw [List.getLast?_append, List.getLast?_reverse, List.head?_map, h2]
      simp [x135w6_last_eq n k hk0]

theorem OMA.solution : type_of% @OMA.S_mo_306781.main := by
  intro n _ k hk
  obtain ⟨l, h, -⟩ := x135w6_gc n k hk
  exact ⟨l, h⟩
