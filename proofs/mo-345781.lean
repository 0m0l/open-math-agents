import OMAStatements.S_mo_345781
import Mathlib

open OMA.S_mo_345781

theorem OMA.solution : type_of% @OMA.S_mo_345781.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c hdvd hsum
    obtain ⟨m, rfl⟩ := hdvd
    omega
  · refine ⟨by norm_num, by norm_num, ?_, fun n => ⟨![0, n], by simp [intD0]⟩⟩
    refine ⟨{
      toFun := fun x => x.1 0
      invFun := fun n => ⟨fun _ => n, by change n - n = 0; ring⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext; funext i
        have h01 : a 1 - a 0 = 0 := ha
        fin_cases i <;> simp <;> omega
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }⟩
  · refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro f; funext i; fin_cases i <;> simp [tetD1, tetD2] <;> ring
    · intro f
      constructor
      · intro hf
        have h0 : f 0 + f 1 = 0 := congrFun hf 0
        have h1 : -f 0 + f 2 = 0 := congrFun hf 1
        have h2 : -f 1 - f 2 = 0 := congrFun hf 2
        have h3 : f 0 + f 3 = 0 := congrFun hf 3
        refine ⟨f 3, funext fun i => ?_⟩
        fin_cases i <;> simp [tetFund] <;> omega
      · rintro ⟨k, rfl⟩; funext i; fin_cases i <;> simp [tetD2, tetFund] <;> ring
    · intro e
      constructor
      · intro he
        have h0 : -(e 0) - e 1 - e 2 = 0 := congrFun he 0
        have h1 : e 0 - e 3 - e 4 = 0 := congrFun he 1
        have h2 : e 1 + e 3 - e 5 = 0 := congrFun he 2
        have h3 : e 2 + e 4 + e 5 = 0 := congrFun he 3
        refine ⟨![e 3, e 4, e 5, 0], funext fun i => ?_⟩
        fin_cases i <;> simp [tetD2] <;> omega
      · rintro ⟨f, rfl⟩; funext i; fin_cases i <;> simp [tetD1, tetD2] <;> ring
    · intro v
      constructor
      · rintro ⟨e, rfl⟩; simp [tetD1]; ring
      · intro hsum
        refine ⟨![-v 0, 0, 0, v 2, v 3, 0], funext fun i => ?_⟩
        fin_cases i <;> simp [tetD1] <;> omega
    · refine ⟨{
        toFun := fun x => x.1 3
        invFun := fun k => ⟨fun i => k * tetFund i, by
          funext i; fin_cases i <;> simp [tetD2, tetFund] <;> ring⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext i
          have h0 : f 0 + f 1 = 0 := congrFun hf 0
          have h1 : -f 0 + f 2 = 0 := congrFun hf 1
          have h3 : f 0 + f 3 = 0 := congrFun hf 3
          fin_cases i <;> simp [tetFund] <;> omega
        right_inv := fun k => by simp [tetFund]
        map_add' := fun _ _ => rfl }⟩
  · norm_num
