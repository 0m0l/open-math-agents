import OMAReductions.R_oeis_a365020_R1_H1_R1

/-!
OEIS A365020. Extend @josephabickel's finite table through 250.
For each k, the witness was found by matching the sum of three
fifth powers with k^5 minus four fifth powers. Only the positive
entries and the identity for each witness need to be checked here.
-/

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a365020_R1_H1_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact ⟨![2, 42, 53, 70, 101, 115, 118], by decide +kernel, by decide +kernel⟩
  · exact ⟨![19, 32, 49, 51, 58, 96, 137], by decide +kernel, by decide +kernel⟩
  · exact ⟨![7, 33, 34, 67, 73, 91, 138], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 14, 41, 42, 103, 117, 123], by decide +kernel, by decide +kernel⟩
  · exact ⟨![8, 22, 33, 47, 68, 97, 140], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 8, 14, 76, 102, 116, 126], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 6, 7, 89, 102, 119, 123], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 18, 42, 54, 78, 116, 136], by decide +kernel, by decide +kernel⟩
  · exact ⟨![7, 12, 32, 69, 73, 123, 133], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 7, 35, 39, 56, 71, 149], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 18, 45, 56, 110, 121, 129], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 20, 20, 32, 72, 96, 148], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 29, 38, 65, 85, 86, 149], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 88, 89, 91, 97, 98, 139], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 30, 36, 87, 98, 125, 135], by decide +kernel, by decide +kernel⟩
  · exact ⟨![10, 11, 100, 100, 110, 117, 128], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 14, 61, 82, 95, 124, 140], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 4, 41, 65, 115, 122, 138], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 24, 45, 63, 82, 135, 139], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 62, 72, 84, 92, 124, 144], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 40, 72, 89, 114, 127, 137], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 25, 87, 95, 107, 133, 134], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 58, 60, 104, 105, 105, 150], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 18, 39, 56, 67, 134, 149], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 64, 66, 85, 85, 91, 160], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 8, 18, 25, 36, 135, 152], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 9, 62, 93, 120, 127, 145], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 20, 56, 76, 92, 126, 156], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 41, 69, 118, 124, 129, 137], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 5, 18, 112, 119, 131, 144], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 5, 28, 53, 65, 127, 162], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 10, 50, 66, 124, 127, 154], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 5, 7, 30, 39, 148, 153], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 18, 34, 39, 102, 113, 167], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 11, 80, 95, 120, 133, 154], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 16, 22, 29, 60, 83, 175], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 28, 42, 107, 130, 140, 147], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 5, 28, 52, 96, 123, 170], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 9, 35, 40, 81, 151, 159], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 11, 59, 71, 129, 145, 154], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 31, 44, 88, 117, 120, 170], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 6, 14, 60, 62, 98, 180], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 18, 27, 57, 135, 150, 153], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 20, 54, 100, 126, 138, 164], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 28, 62, 80, 122, 153, 159], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 18, 18, 61, 102, 102, 182], by decide +kernel, by decide +kernel⟩
  · exact ⟨![5, 16, 84, 87, 95, 155, 165], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 68, 69, 88, 111, 121, 179], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 18, 70, 98, 101, 108, 183], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 14, 63, 78, 142, 152, 160], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 35, 69, 103, 108, 109, 184], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 37, 42, 116, 133, 139, 171], by decide +kernel, by decide +kernel⟩
  · exact ⟨![5, 17, 122, 122, 134, 139, 164], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 38, 60, 109, 116, 140, 179], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 52, 53, 53, 137, 140, 178], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 37, 40, 91, 118, 148, 180], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 4, 51, 54, 81, 112, 194], by decide +kernel, by decide +kernel⟩
  · exact ⟨![7, 18, 34, 132, 136, 153, 168], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 13, 14, 54, 71, 166, 179], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 46, 67, 87, 91, 101, 197], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 20, 51, 60, 90, 149, 190], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 7, 48, 87, 105, 159, 185], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 3, 52, 54, 58, 136, 197], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 13, 67, 113, 116, 159, 184], by decide +kernel, by decide +kernel⟩
  · exact ⟨![5, 85, 115, 128, 142, 162, 168], by decide +kernel, by decide +kernel⟩
  · exact ⟨![5, 28, 30, 40, 110, 166, 187], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 3, 40, 100, 107, 152, 194], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 4, 10, 108, 118, 126, 200], by decide +kernel, by decide +kernel⟩
  · exact ⟨![6, 22, 72, 81, 86, 180, 182], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 5, 53, 101, 107, 179, 182], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 13, 91, 96, 119, 139, 201], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 57, 77, 78, 94, 154, 201], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 28, 64, 113, 122, 131, 204], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 10, 36, 56, 92, 106, 212], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 15, 95, 139, 162, 170, 171], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 15, 19, 51, 171, 174, 175], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 28, 40, 140, 144, 147, 197], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 4, 6, 61, 106, 124, 214], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 12, 32, 39, 69, 153, 211], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 47, 65, 66, 79, 188, 194], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 30, 37, 75, 76, 113, 219], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 8, 17, 70, 79, 166, 210], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 17, 23, 35, 178, 179, 180], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 11, 84, 91, 105, 170, 209], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 7, 115, 126, 142, 173, 199], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 28, 134, 152, 156, 164, 191], by decide +kernel, by decide +kernel⟩
  · exact ⟨![7, 9, 18, 19, 126, 126, 222], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 43, 75, 87, 105, 193, 201], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 31, 52, 152, 167, 175, 191], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 35, 45, 57, 86, 178, 215], by decide +kernel, by decide +kernel⟩
  · exact ⟨![5, 14, 61, 65, 121, 166, 219], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 28, 92, 100, 164, 190, 196], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 8, 143, 152, 162, 167, 198], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 40, 86, 95, 124, 184, 214], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 11, 17, 71, 111, 121, 232], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 4, 25, 114, 151, 175, 216], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 8, 46, 113, 138, 155, 226], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 31, 54, 78, 112, 204, 208], by decide +kernel, by decide +kernel⟩
  · exact ⟨![7, 53, 74, 79, 91, 152, 233], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 17, 31, 45, 90, 149, 235], by decide +kernel, by decide +kernel⟩
  · exact ⟨![6, 15, 95, 101, 152, 153, 229], by decide +kernel, by decide +kernel⟩
  · exact ⟨![3, 59, 77, 131, 173, 197, 202], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 45, 81, 99, 143, 195, 218], by decide +kernel, by decide +kernel⟩
  · exact ⟨![4, 24, 36, 76, 180, 200, 204], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 36, 48, 78, 99, 165, 237], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 36, 45, 68, 120, 122, 243], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 18, 42, 54, 75, 182, 235], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 10, 43, 52, 103, 205, 224], by decide +kernel, by decide +kernel⟩
  · exact ⟨![2, 8, 25, 40, 154, 176, 234], by decide +kernel, by decide +kernel⟩
  · exact ⟨![1, 43, 127, 144, 149, 150, 236], by decide +kernel, by decide +kernel⟩
