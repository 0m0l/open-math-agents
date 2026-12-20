import OMAStatements.S_mo_320325
import Mathlib

-- Problem: mo-320325
-- Upstream: https://mathoverflow.net/questions/320325
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_320325
namespace OMA.Aux_mo_320325

theorem mono (a b : D6Weight) (h : D6WeightLE a b) : d6WeylDim a ≤ d6WeylDim b := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  have aux (rs : List D6Weight) : prodD6Roots rs a ≤ prodD6Roots rs b := by
    induction rs with
    | nil => exact le_rfl
    | cons r rs ih =>
      apply Nat.mul_le_mul _ ih
      unfold evalD6Root
      gcongr
  exact Nat.div_le_div_right (aux d6PosRoots)

def dims : List Nat :=
  [1, 12, 32, 66, 77, 220, 352, 462, 495, 560, 792, 1287, 1638, 1728, 2079, 2112, 2860, 4004, 4224, 4752, 4928, 8008, 8085, 8800, 9152, 9504, 11011, 11088, 11232, 13728, 14014, 21021, 21450, 23100, 27027, 27456, 28314, 32032, 35750, 36036, 36960, 41184, 43680, 45045, 45760, 48048, 48114, 54912, 55055, 57344, 63206, 66528, 75504, 82368, 84942, 90090, 91520, 96096, 99099, 100672, 112112, 112320, 132132, 133056]

def scan (low : Nat → Nat) (test : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if 134805 < low n then true else test n && scan low test fuel (n+1)

theorem sound {low : Nat → Nat} {test : Nat → Bool} {fuel n k : Nat}
    (h : scan low test fuel n = true) (hn : n ≤ k)
    (bound : ∀ i, i ≤ k → low i ≤ 134805) : test k = true := by
  induction fuel generalizing n with
  | zero => contradiction
  | succ fuel ih =>
    rw [scan, if_neg (Nat.not_lt.mpr (bound n hn)), Bool.and_eq_true] at h
    rcases hn.eq_or_lt with rfl | lt
    · exact h.1
    · exact ih h.2 lt

def checkAll : Bool :=
  scan (fun a => d6WeylDim (a, 0, 0, 0, 0, 0)) (fun a =>
    scan (fun b => d6WeylDim (a, b, 0, 0, 0, 0)) (fun b =>
      scan (fun c => d6WeylDim (a, b, c, 0, 0, 0)) (fun c =>
        scan (fun d => d6WeylDim (a, b, c, d, 0, 0)) (fun d =>
          scan (fun e => d6WeylDim (a, b, c, d, e, 0)) (fun e =>
            scan (fun f => d6WeylDim (a, b, c, d, e, f)) (fun f =>
              dims.contains (d6WeylDim (a,b,c,d,e,f))) 12 0) 12 0) 12 0) 12 0) 12 0) 12 0

theorem checked : checkAll = true := by decide +kernel

theorem cover (w : D6Weight) (h : d6WeylDim w ≤ 134805) : d6WeylDim w ∈ dims := by
  obtain ⟨a,b,c,d,e,f⟩ := w
  have h0 := checked
  unfold checkAll at h0
  have h1 := sound h0 (Nat.zero_le a) (fun j hj => le_trans (mono _ (a,b,c,d,e,f)
    ⟨hj, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) h)
  have h2 := sound h1 (Nat.zero_le b) (fun j hj => le_trans (mono _ (a,b,c,d,e,f)
    ⟨le_rfl, hj, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) h)
  have h3 := sound h2 (Nat.zero_le c) (fun j hj => le_trans (mono _ (a,b,c,d,e,f)
    ⟨le_rfl, le_rfl, hj, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) h)
  have h4 := sound h3 (Nat.zero_le d) (fun j hj => le_trans (mono _ (a,b,c,d,e,f)
    ⟨le_rfl, le_rfl, le_rfl, hj, Nat.zero_le _, Nat.zero_le _⟩) h)
  have h5 := sound h4 (Nat.zero_le e) (fun j hj => le_trans (mono _ (a,b,c,d,e,f)
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hj, Nat.zero_le _⟩) h)
  have h6 := sound h5 (Nat.zero_le f) (fun j hj => le_trans (mono _ (a,b,c,d,e,f)
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, hj⟩) h)
  exact List.contains_iff_mem.mp h6

theorem singles : ∀ n ∈ dims, n ≠ 134805 ∧ n ≠ 44 ∧ n ≠ 99 ∧ n ≠ 891 ∧ n ≠ 945 := by
  decide +kernel

theorem pairs : ∀ n ∈ dims, ∀ m ∈ dims, n + m ≠ 134805 := by
  decide +kernel

end OMA.Aux_mo_320325
open OMA.Aux_mo_320325

theorem OMA.solution : type_of% @OMA.S_mo_320325.main := by
  refine ⟨?_, mono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g I M
    have zero_add (v : M.V) : M.vadd M.vzero v = v := by
      rw [M.vadd_comm, M.vadd_zero]
    have neg_zero : M.vneg M.vzero = M.vzero := by
      simpa only [zero_add] using M.vadd_neg M.vzero
    let S : ConcreteLieSubmodule M := {
      mem := IsIdealInvariant I M
      zero_mem := fun x _ => M.act_zero_right x
      add_mem := by
        intro u v hu hv x hx
        rw [M.act_add_right, hu x hx, hv x hx, M.vadd_zero]
      neg_mem := by
        intro v hv x hx
        rw [M.act_neg_right, hv x hx, neg_zero]
      act_mem := by
        intro x v hv y hy
        have h := hv _ (I.bracket_mem x hy)
        rw [M.act_bracket, hv y hy, M.act_zero_right, zero_add] at h
        have t := M.vadd_neg (M.act y (M.act x v))
        rw [h, M.vadd_zero] at t
        exact t }
    refine ⟨⟨S, fun _ => Iff.rfl⟩, ?_⟩
    rintro irr ⟨v, hn, hv⟩ x hx u
    rcases irr S with trivial | all
    · exact (hn (trivial v hv)).elim
    · exact all u x hx
  · intro a ha
    exact (singles _ (cover a ha.le)).1 ha
  · intro a b hab
    exact pairs _ (cover a (by omega)) _ (cover b (by omega)) hab
  · intro a
    by_cases h : d6WeylDim a ≤ 134805
    · exact (singles _ (cover a h)).2
    · omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
