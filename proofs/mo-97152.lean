import OMAStatements.S_mo_97152

open OMA.S_mo_97152
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace OMA.P_mo_97152

def hit (t : Code) (c : Code) (j : ℕ) : Bool :=
  decide (evaln j t (Encodable.encode c) = some 0)

noncomputable def G' (t : Code) (c : Code) (k : ℕ) : Part ℕ :=
  (Nat.rfind fun j => Part.some (hit t c j || !hit t c k)).map fun T =>
    bif hit t c k then Nat.pair (Encodable.encode (1 : ℤ)) T
    else Nat.pair (Encodable.encode (0 : ℤ)) 0

noncomputable def G (t : Code) (c : Code) (n : ℕ) : Part ℕ := G' t c n.unpair.2

lemma rv (a : ℤ) (T : ℕ) :
    rationalValue (Nat.pair (Encodable.encode a) T) = (a : ℝ) / ((T : ℝ) + 1) := by
  simp only [rationalValue, Nat.unpair_pair, Denumerable.ofNat_encode]

lemma hit_prim (t : Code) : Primrec fun p : Code × ℕ => hit t p.1 p.2 := by
  have h1 : Primrec fun p : Code × ℕ => evaln p.2 t (Encodable.encode p.1) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const t))
        (Primrec.encode.comp Primrec.fst))
  exact (Primrec.eq.comp h1 (Primrec.const (some 0))).decide

lemma G_part (t : Code) : Partrec₂ (G t) := by
  have hP := hit_prim t
  have hA : Primrec fun q : (Code × ℕ) × ℕ => hit t q.1.1 q.2 :=
    hP.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hB : Primrec fun q : (Code × ℕ) × ℕ => hit t q.1.1 q.1.2.unpair.2 :=
    hP.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
  have hpred : Primrec fun q : (Code × ℕ) × ℕ =>
      (hit t q.1.1 q.2 || !hit t q.1.1 q.1.2.unpair.2) :=
    Primrec.or.comp hA (Primrec.not.comp hB)
  have hmap : Primrec fun q : (Code × ℕ) × ℕ =>
      bif hit t q.1.1 q.1.2.unpair.2 then Nat.pair (Encodable.encode (1 : ℤ)) q.2
      else Nat.pair (Encodable.encode (0 : ℤ)) 0 :=
    Primrec.cond hB (Primrec₂.natPair.comp (Primrec.const _) Primrec.snd) (Primrec.const _)
  have hr : Partrec fun p : Code × ℕ =>
      Nat.rfind fun j => Part.some (hit t p.1 j || !hit t p.1 p.2.unpair.2) :=
    Partrec.rfind (p := fun (p : Code × ℕ) (j : ℕ) =>
      Part.some (hit t p.1 j || !hit t p.1 p.2.unpair.2)) hpred.to_comp.partrec
  exact Partrec.map (g := fun (p : Code × ℕ) (T : ℕ) =>
      bif hit t p.1 p.2.unpair.2 then Nat.pair (Encodable.encode (1 : ℤ)) T
      else Nat.pair (Encodable.encode (0 : ℤ)) 0) hr hmap.to_comp

lemma G'_true (t c : Code) (k T : ℕ) (hk : hit t c k = true) (hT : hit t c T = true)
    (hmin : ∀ m < T, hit t c m = false) :
    Nat.pair (Encodable.encode (1 : ℤ)) T ∈ G' t c k := by
  unfold G'
  rw [hk]
  have hm : T ∈ Nat.rfind fun j => Part.some (hit t c j || !true) :=
    Nat.mem_rfind.2 ⟨by simp [hT], fun {m} hm => by simp [hmin m hm]⟩
  exact Part.mem_map (fun T => bif true then Nat.pair (Encodable.encode (1 : ℤ)) T
    else Nat.pair (Encodable.encode (0 : ℤ)) 0) hm

lemma G'_false (t c : Code) (k : ℕ) (hk : hit t c k = false) :
    Nat.pair (Encodable.encode (0 : ℤ)) 0 ∈ G' t c k := by
  unfold G'
  rw [hk]
  have hm : 0 ∈ Nat.rfind fun j => Part.some (hit t c j || !false) :=
    Nat.mem_rfind.2 ⟨by simp, fun {m} hm => absurd hm (Nat.not_lt_zero m)⟩
  exact Part.mem_map (fun T => bif false then Nat.pair (Encodable.encode (1 : ℤ)) T
    else Nat.pair (Encodable.encode (0 : ℤ)) 0) hm

lemma hit_iff (t c : Code) (j : ℕ) :
    hit t c j = true ↔ evaln j t (Encodable.encode c) = some 0 := by
  simp [hit]

end OMA.P_mo_97152

open OMA.P_mo_97152 in
theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨t, ht⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ (G_part t)
  have hGn : ∀ x k : ℕ, c.eval (Nat.pair x k) = G' t c k := by
    intro x k
    rw [hc]
    simp [G]
  by_cases hB : ∃ j, hit t c j = true
  · classical
    let T := Nat.find hB
    have hT : hit t c T = true := Nat.find_spec hB
    have hmin : ∀ m < T, hit t c m = false := fun m hm => by
      simpa using Nat.find_min hB hm
    have h0 : (0 : ℕ) ∈ t.eval (Encodable.encode c) :=
      evaln_sound (Option.mem_def.2 ((hit_iff t c T).1 hT))
    have hrep : Represents c (fun _ => 1 / ((T : ℝ) + 1)) := by
      intro x k _
      rw [hGn]
      by_cases hk : hit t c k = true
      · refine ⟨_, G'_true t c k T hk hT hmin, ?_⟩
        rw [rv, Int.cast_one, sub_self, abs_zero]
        positivity
      · have hk' : hit t c k = false := by simpa using hk
        have hlt : k < T := by
          by_contra hge
          apply hk
          rw [hit_iff]
          exact Option.mem_def.1
            (evaln_mono (not_lt.1 hge) (Option.mem_def.2 ((hit_iff t c T).1 hT)))
        refine ⟨_, G'_false t c k hk', ?_⟩
        have hle : ((k : ℝ) + 1) ≤ (T : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ T + 1)
        rw [rv, Int.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) hle
    rcases ht c _ continuousOn_const hrep with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (Part.mem_unique h1 h0) (by decide)
    · exact h2 (fun x _ => by positivity)
  · have hall : ∀ j, hit t c j = false := fun j => by
      simpa using fun h => hB ⟨j, h⟩
    have hrep : Represents c (fun _ => (0 : ℝ)) := by
      intro x k _
      rw [hGn]
      refine ⟨_, G'_false t c k (hall k), ?_⟩
      rw [rv, Int.cast_zero, zero_div, sub_self, abs_zero]
      positivity
    rcases ht c _ continuousOn_const hrep with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact lt_irrefl _ (h1 0 ⟨le_refl _, zero_le_one⟩)
    · obtain ⟨j, hj⟩ := evaln_complete.1 h2
      exact hB ⟨j, (hit_iff t c j).2 (Option.mem_def.1 hj)⟩
