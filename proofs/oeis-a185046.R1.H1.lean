import OMAReductions.R_oeis_a185046_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a185046_R1.H1 := by
  intro m h300
  interval_cases m
  · intro ho; exact absurd ho (by decide)
  · intro _ hc; exact absurd ⟨1, by norm_num⟩ hc
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 59, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1093, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1091, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 653, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ hc; exact absurd ⟨3, by norm_num⟩ hc
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3413, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨37, 25309, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 647, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 41, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 149, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨37, 25303, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 641, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨31, 14869, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨53, 74411, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨31, 14867, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1069, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨23, 6053, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 29, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 137, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1063, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨23, 6047, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1061, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3391, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨421, 37309189, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨47, 51869, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 127, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 17, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 619, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1051, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨43, 39703, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 11, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 613, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨61, 113437, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨23, 6029, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3373, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 5, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 3, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨5, 2, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨53, 74377, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ hc; exact absurd ⟨5, by norm_num⟩ hc
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2393, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 107, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1033, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 599, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1031, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 103, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨113, 721379, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 101, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨373, 25947487, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 593, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2383, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 97, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2381, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨23, 6007, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1021, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 587, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1019, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨67, 150301, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨29, 12113, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨37, 25243, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨47, 51827, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1013, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3343, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨29, 12107, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 1009, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨347, 20890871, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨41, 34369, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 79, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨29, 12101, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 571, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨73, 194413, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 569, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨29, 12097, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2357, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 71, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 997, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 563, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨89, 352381, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 67, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2351, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3323, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 991, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 557, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2347, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨113, 721337, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 59, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨97, 456223, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨47, 51797, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 983, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3313, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2339, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨61, 113371, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨83, 285773, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 977, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨19, 3307, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2333, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨193, 3594403, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨59, 102563, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 971, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 43, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨113, 721319, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 41, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 967, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨191, 3483803, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨41, 34327, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 37, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨89, 352349, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨31, 14759, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨37, 25189, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨59, 102551, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨193, 3594389, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨41, 34319, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 29, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨37, 25183, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨11, 521, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨13, 953, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨43, 39607, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨17, 2309, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
  · intro _ _; exact ⟨61, 113341, by norm_num, by norm_num, by norm_num⟩
  · intro ho; exact absurd ho (by decide)
