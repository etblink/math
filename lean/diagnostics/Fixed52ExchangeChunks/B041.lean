import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ExchangeRecordBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.B041
open OAI.BFSSQuantum FCP.BFSSFixed52

/-! Literal block 41, pinned to the exact original six-character records. -/
private def textRecords (b : Fin 256) (s : String) : List (ℕ × ℤ) :=
  (blockRecords s.toList).map fun r => (65536 * b.val + r.1, r.2)

private theorem textRecords_append (b : Fin 256) (s t : String)
    (h : s.toList.length % 6 = 0) :
    textRecords b (s ++ t) = textRecords b s ++ textRecords b t := by
  unfold textRecords
  rw [String.toList_append, blockRecords_append_aligned _ _ h, List.map_append]

private def src0 : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6)]
private def dst0 : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6)]

private theorem decode0 : textRecords 41 "124976125286126484128a86" = src0 := by
  decide +kernel

private theorem transform0 : src0.map exchangeRecord = dst0 := by
  decide +kernel

private def src1 : List (ℕ × ℤ) := [(2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6)]
private def dst1 : List (ℕ × ℤ) := [(3281697, 12), (3281546, 4), (3281553, -44), (3283041, 6)]

private theorem decode1 : textRecords 41 "12918c130c84132154145186" = src1 := by
  decide +kernel

private theorem transform1 : src1.map exchangeRecord = dst1 := by
  decide +kernel

private def src2 : List (ℕ × ℤ) := [(2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4)]
private def dst2 : List (ℕ × ℤ) := [(3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4)]

private theorem decode2 : textRecords 41 "14898614927614a484151484" = src2 := by
  decide +kernel

private theorem transform2 : src2.map exchangeRecord = dst2 := by
  decide +kernel

private def src3 : List (ℕ × ℤ) := [(2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44)]
private def dst3 : List (ℕ × ℤ) := [(3283092, 10), (3281994, 10), (3282001, 4), (3282210, -44)]

private theorem decode3 : textRecords 41 "15228a184c8a186184189454" = src3 := by
  decide +kernel

private theorem transform3 : src3.map exchangeRecord = dst3 := by
  decide +kernel

private def src4 : List (ℕ × ℤ) := [(2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8)]
private def dst4 : List (ℕ × ℤ) := [(3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8)]

private theorem decode4 : textRecords 41 "18a284190984191284192478" = src4 := by
  decide +kernel

private theorem transform4 : src4.map exchangeRecord = dst4 := by
  decide +kernel

private def src5 : List (ℕ × ℤ) := [(2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26)]
private def dst5 : List (ℕ × ℤ) := [(3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26)]

private theorem decode5 : textRecords 41 "22929a22a466231466232266" = src5 := by
  decide +kernel

private theorem transform5 : src5.map exchangeRecord = dst5 := by
  decide +kernel

private def src6 : List (ℕ × ℤ) := [(2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8)]
private def dst6 : List (ℕ × ℤ) := [(3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8)]

private theorem decode6 : textRecords 41 "24497a24528824647e248a88" = src6 := by
  decide +kernel

private theorem transform6 : src6.map exchangeRecord = dst6 := by
  decide +kernel

private def src7 : List (ℕ × ℤ) := [(2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13)]
private def dst7 : List (ℕ × ℤ) := [(3295521, 8), (3295370, -2), (3295377, -2), (3294306, 13)]

private theorem decode7 : textRecords 41 "249188250c7e25217e28548d" = src7 := by
  decide +kernel

private theorem transform7 : src7.map exchangeRecord = dst7 := by
  decide +kernel

private def src8 : List (ℕ × ℤ) := [(2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13)]
private def dst8 : List (ℕ × ℤ) := [(3294292, 13), (3294474, 13), (3294481, 13), (3294348, 13)]

private theorem decode8 : textRecords 41 "28628d288c8d28a18d290a8d" = src8 := by
  decide +kernel

private theorem transform8 : src8.map exchangeRecord = dst8 := by
  decide +kernel

private def src9 : List (ℕ × ℤ) := [(2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52)]
private def dst9 : List (ℕ × ℤ) := [(3294369, 13), (3285578, -26), (3285585, 13), (3285794, 52)]

private theorem decode9 : textRecords 41 "29118d424c6642618d4294b4" = src9 := by
  decide +kernel

private theorem transform9 : src9.map exchangeRecord = dst9 := by
  decide +kernel

private def src10 : List (ℕ × ℤ) := [(2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26)]
private def dst10 : List (ℕ × ℤ) := [(3285780, 13), (3285641, 13), (3285668, 13), (3285650, -26)]

private theorem decode10 : textRecords 41 "42a28d43098d43128d432466" = src10 := by
  decide +kernel

private theorem transform10 : src10.map exchangeRecord = dst10 := by
  decide +kernel

private def src11 : List (ℕ × ℤ) := [(2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11)]
private def dst11 : List (ℕ × ℤ) := [(3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11)]

private theorem decode11 : textRecords 41 "44548d44627b448c8d44a175" = src11 := by
  decide +kernel

private theorem transform11 : src11.map exchangeRecord = dst11 := by
  decide +kernel

private def src12 : List (ℕ × ℤ) := [(2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11)]
private def dst12 : List (ℕ × ℤ) := [(3287180, -5), (3287201, -11), (3286089, -2), (3286116, -11)]

private theorem decode12 : textRecords 41 "450a7b45117548497e485275" = src12 := by
  decide +kernel

private theorem transform12 : src12.map exchangeRecord = dst12 := by
  decide +kernel

private def src13 : List (ℕ × ℤ) := [(2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13)]
private def dst13 : List (ℕ × ℤ) := [(3286098, 13), (3286284, -11), (3286305, 4), (3286154, 13)]

private theorem decode13 : textRecords 41 "48648d488a75489184490c8d" = src13 := by
  decide +kernel

private theorem transform13 : src13.map exchangeRecord = dst13 := by
  decide +kernel

private def src14 : List (ℕ × ℤ) := [(2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39)]
private def dst14 : List (ℕ × ℤ) := [(3286161, -2), (3308400, 15), (3308456, 15), (3307248, -39)]

private theorem decode14 : textRecords 41 "49217e76f08f77988f7b7059" = src14 := by
  decide +kernel

private theorem transform14 : src14.map exchangeRecord = dst14 := by
  decide +kernel

private def src15 : List (ℕ × ℤ) := [(2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24)]
private def dst15 : List (ℕ × ℤ) := [(3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24)]

private theorem decode15 : textRecords 41 "7ba8597cd87a7d686e7db098" = src15 := by
  decide +kernel

private theorem transform15 : src15.map exchangeRecord = dst15 := by
  decide +kernel

private def src16 : List (ℕ × ℤ) := [(2720387, -6), (2720517, 48), (2720835, -6), (2721030, -6)]
private def dst16 : List (ℕ × ℤ) := [(3310341, -6), (3310211, 48), (3311685, -6), (3311750, 6)]

private theorem decode16 : textRecords 41 "82837a8305b084437a85067a" = src16 := by
  decide +kernel

private theorem transform16 : src16.map exchangeRecord = dst16 := by
  decide +kernel

private def src17 : List (ℕ × ℤ) := [(2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5)]
private def dst17 : List (ℕ × ℤ) := [(3310659, 6), (3310854, 48), (3332940, -5), (3332961, -5)]

private theorem decode17 : textRecords 41 "884586888650b6ca7bb6d17b" = src17 := by
  decide +kernel

private theorem transform17 : src17.map exchangeRecord = dst17 := by
  decide +kernel

private def src18 : List (ℕ × ℤ) := [(2733900, 11), (2733921, 11), (2733972, 13), (2733986, 13)]
private def dst18 : List (ℕ × ℤ) := [(3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13)]

private theorem decode18 : textRecords 41 "b74c8bb7618bb7948db7a28d" = src18 := by
  decide +kernel

private theorem transform18 : src18.map exchangeRecord = dst18 := by
  decide +kernel

private def src19 : List (ℕ × ℤ) := [(2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13)]
private def dst19 : List (ℕ × ℤ) := [(3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13)]

private theorem decode19 : textRecords 41 "bacc73bae173bb4a8dbb518d" = src19 := by
  decide +kernel

private theorem transform19 : src19.map exchangeRecord = dst19 := by
  decide +kernel

private def src20 : List (ℕ × ℤ) := [(2734985, 26), (2734994, 26), (2735012, -52), (2735316, -11)]
private def dst20 : List (ℕ × ℤ) := [(3331977, -26), (3332004, -26), (3331986, 52), (3333474, 11)]

private theorem decode20 : textRecords 41 "bb899abb929abba44cbcd475" = src20 := by
  decide +kernel

private theorem transform20 : src20.map exchangeRecord = dst20 := by
  decide +kernel

private def src21 : List (ℕ × ℤ) := [(2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4)]
private def dst21 : List (ℕ × ℤ) := [(3333460, 11), (3333321, -2), (3333348, -2), (3333330, 4)]

private theorem decode21 : textRecords 41 "bce275bd4982bd5282bd647c" = src21 := by
  decide +kernel

private theorem transform21 : src21.map exchangeRecord = dst21 := by
  decide +kernel

private def src22 : List (ℕ × ℤ) := [(2735498, 13), (2735505, 13), (2741964, -13), (2741985, 2)]
private def dst22 : List (ℕ × ℤ) := [(3333516, 13), (3333537, 13), (3324746, -13), (3324753, 2)]

private theorem decode22 : textRecords 41 "bd8a8dbd918dd6cc73d6e182" = src22 := by
  decide +kernel

private theorem transform22 : src22.map exchangeRecord = dst22 := by
  decide +kernel

private def src23 : List (ℕ × ℤ) := [(2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13)]
private def dst23 : List (ℕ × ℤ) := [(3324620, -5), (3324641, -11), (3324809, 13), (3324836, 13)]

private theorem decode23 : textRecords 41 "d74a7bd75175d78973d79273" = src23 := by
  decide +kernel

private theorem transform23 : src23.map exchangeRecord = dst23 := by
  decide +kernel

private def src24 : List (ℕ × ℤ) := [(2742180, 26), (2742986, -11), (2742993, 4), (2743116, -13)]
private def dst24 : List (ℕ × ℤ) := [(3324818, -26), (3323724, -11), (3323745, 4), (3323594, -13)]

private theorem decode24 : textRecords 41 "d7a49adaca75dad184db4c73" = src24 := by
  decide +kernel

private theorem transform24 : src24.map exchangeRecord = dst24 := by
  decide +kernel

private def src25 : List (ℕ × ℤ) := [(2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2)]
private def dst25 : List (ℕ × ℤ) := [(3323601, 11), (3323810, -52), (3323796, -13), (3325257, -2)]

private theorem decode25 : textRecords 41 "db618bdb94b4dba28ddcc982" = src25 := by
  decide +kernel

private theorem transform25 : src25.map exchangeRecord = dst25 := by
  decide +kernel

private def src26 : List (ℕ × ℤ) := [(2743506, 11), (2743524, -13), (2743636, 13), (2743650, -5)]
private def dst26 : List (ℕ × ℤ) := [(3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5)]

private theorem decode26 : textRecords 41 "dcd28bdce473dd548ddd627b" = src26 := by
  decide +kernel

private theorem transform26 : src26.map exchangeRecord = dst26 := by
  decide +kernel

private def src27 : List (ℕ × ℤ) := [(2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2)]
private def dst27 : List (ℕ × ℤ) := [(3325322, 26), (3325329, -13), (3337058, -13), (3337044, 2)]

private theorem decode27 : textRecords 41 "dd8c9adda173e6d48de6e27e" = src27 := by
  decide +kernel

private theorem transform27 : src27.map exchangeRecord = dst27 := by
  decide +kernel

private def src28 : List (ℕ × ℤ) := [(2746185, 11), (2746194, 2), (2746212, -13), (2746250, 4)]
private def dst28 : List (ℕ × ℤ) := [(3336905, -11), (3336932, -2), (3336914, 13), (3337100, 4)]

private theorem decode28 : textRecords 41 "e7498be75282e76473e78a84" = src28 := by
  decide +kernel

private theorem transform28 : src28.map exchangeRecord = dst28 := by
  decide +kernel

private def src29 : List (ℕ × ℤ) := [(2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26)]
private def dst29 : List (ℕ × ℤ) := [(3337121, -11), (3336009, 13), (3336036, 13), (3336018, -26)]

private theorem decode29 : textRecords 41 "e79175eac973ead273eae49a" = src29 := by
  decide +kernel

private theorem transform29 : src29.map exchangeRecord = dst29 := by
  decide +kernel

private def src30 : List (ℕ × ℤ) := [(2747220, -26), (2747234, 13), (2747276, -52), (2747297, -13)]
private def dst30 : List (ℕ × ℤ) := [(3335906, 26), (3335892, -13), (3336074, -52), (3336081, -13)]

private theorem decode30 : textRecords 41 "eb5466eb628deb8c4ceba173" = src30 := by
  decide +kernel

private theorem transform30 : src30.map exchangeRecord = dst30 := by
  decide +kernel

private def src31 : List (ℕ × ℤ) := [(2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5)]
private def dst31 : List (ℕ × ℤ) := [(3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5)]

private theorem decode31 : textRecords 41 "ecca75ecd17bed4c73ed6185" = src31 := by
  decide +kernel

private theorem transform31 : src31.map exchangeRecord = dst31 := by
  decide +kernel

private def src32 : List (ℕ × ℤ) := [(2747796, 13), (2747810, -11)]
private def dst32 : List (ℕ × ℤ) := [(3337634, -13), (3337620, 11)]

private theorem decode32 : textRecords 41 "ed948deda275" = src32 := by
  decide +kernel

private theorem transform32 : src32.map exchangeRecord = dst32 := by
  decide +kernel

private theorem decodeTail33 : textRecords 41 "" = [] := rfl
private theorem mapTail33 : ([] : List (ℕ × ℤ)).map exchangeRecord = [] := rfl

private theorem decodeTail32 :
    textRecords 41 ("ed948deda275" ++ "") = (src32 ++ []) := by
  exact (textRecords_append 41 "ed948deda275" "" (by decide +kernel)).trans
    (congrArg₂ List.append decode32 decodeTail33)

private theorem mapTail32 :
    ((src32 ++ [])).map exchangeRecord = (dst32 ++ []) := by
  rw [List.map_append, transform32, mapTail33]

private theorem decodeTail31 :
    textRecords 41 ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")) = (src31 ++ (src32 ++ [])) := by
  exact (textRecords_append 41 "ecca75ecd17bed4c73ed6185" ("ed948deda275" ++ "") (by decide +kernel)).trans
    (congrArg₂ List.append decode31 decodeTail32)

private theorem mapTail31 :
    ((src31 ++ (src32 ++ []))).map exchangeRecord = (dst31 ++ (dst32 ++ [])) := by
  rw [List.map_append, transform31, mapTail32]

private theorem decodeTail30 :
    textRecords 41 ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))) = (src30 ++ (src31 ++ (src32 ++ []))) := by
  exact (textRecords_append 41 "eb5466eb628deb8c4ceba173" ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")) (by decide +kernel)).trans
    (congrArg₂ List.append decode30 decodeTail31)

private theorem mapTail30 :
    ((src30 ++ (src31 ++ (src32 ++ [])))).map exchangeRecord = (dst30 ++ (dst31 ++ (dst32 ++ []))) := by
  rw [List.map_append, transform30, mapTail31]

private theorem decodeTail29 :
    textRecords 41 ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))) = (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))) := by
  exact (textRecords_append 41 "e79175eac973ead273eae49a" ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))) (by decide +kernel)).trans
    (congrArg₂ List.append decode29 decodeTail30)

private theorem mapTail29 :
    ((src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))).map exchangeRecord = (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))) := by
  rw [List.map_append, transform29, mapTail30]

private theorem decodeTail28 :
    textRecords 41 ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))) = (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))) := by
  exact (textRecords_append 41 "e7498be75282e76473e78a84" ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))) (by decide +kernel)).trans
    (congrArg₂ List.append decode28 decodeTail29)

private theorem mapTail28 :
    ((src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))).map exchangeRecord = (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))) := by
  rw [List.map_append, transform28, mapTail29]

private theorem decodeTail27 :
    textRecords 41 ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))) = (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))) := by
  exact (textRecords_append 41 "dd8c9adda173e6d48de6e27e" ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode27 decodeTail28)

private theorem mapTail27 :
    ((src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))).map exchangeRecord = (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))) := by
  rw [List.map_append, transform27, mapTail28]

private theorem decodeTail26 :
    textRecords 41 ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))) = (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))) := by
  exact (textRecords_append 41 "dcd28bdce473dd548ddd627b" ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode26 decodeTail27)

private theorem mapTail26 :
    ((src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))).map exchangeRecord = (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))) := by
  rw [List.map_append, transform26, mapTail27]

private theorem decodeTail25 :
    textRecords 41 ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))) = (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))) := by
  exact (textRecords_append 41 "db618bdb94b4dba28ddcc982" ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode25 decodeTail26)

private theorem mapTail25 :
    ((src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))).map exchangeRecord = (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))) := by
  rw [List.map_append, transform25, mapTail26]

private theorem decodeTail24 :
    textRecords 41 ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))) = (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))) := by
  exact (textRecords_append 41 "d7a49adaca75dad184db4c73" ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode24 decodeTail25)

private theorem mapTail24 :
    ((src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))).map exchangeRecord = (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))) := by
  rw [List.map_append, transform24, mapTail25]

private theorem decodeTail23 :
    textRecords 41 ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))) = (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))) := by
  exact (textRecords_append 41 "d74a7bd75175d78973d79273" ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode23 decodeTail24)

private theorem mapTail23 :
    ((src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))).map exchangeRecord = (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))) := by
  rw [List.map_append, transform23, mapTail24]

private theorem decodeTail22 :
    textRecords 41 ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))) = (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))) := by
  exact (textRecords_append 41 "bd8a8dbd918dd6cc73d6e182" ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode22 decodeTail23)

private theorem mapTail22 :
    ((src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))).map exchangeRecord = (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))) := by
  rw [List.map_append, transform22, mapTail23]

private theorem decodeTail21 :
    textRecords 41 ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))) = (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))) := by
  exact (textRecords_append 41 "bce275bd4982bd5282bd647c" ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode21 decodeTail22)

private theorem mapTail21 :
    ((src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))).map exchangeRecord = (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))) := by
  rw [List.map_append, transform21, mapTail22]

private theorem decodeTail20 :
    textRecords 41 ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))) = (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))) := by
  exact (textRecords_append 41 "bb899abb929abba44cbcd475" ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode20 decodeTail21)

private theorem mapTail20 :
    ((src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))).map exchangeRecord = (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))) := by
  rw [List.map_append, transform20, mapTail21]

private theorem decodeTail19 :
    textRecords 41 ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))) = (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))) := by
  exact (textRecords_append 41 "bacc73bae173bb4a8dbb518d" ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode19 decodeTail20)

private theorem mapTail19 :
    ((src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))).map exchangeRecord = (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))) := by
  rw [List.map_append, transform19, mapTail20]

private theorem decodeTail18 :
    textRecords 41 ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))) = (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))) := by
  exact (textRecords_append 41 "b74c8bb7618bb7948db7a28d" ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode18 decodeTail19)

private theorem mapTail18 :
    ((src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))).map exchangeRecord = (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))) := by
  rw [List.map_append, transform18, mapTail19]

private theorem decodeTail17 :
    textRecords 41 ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))) = (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))) := by
  exact (textRecords_append 41 "884586888650b6ca7bb6d17b" ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode17 decodeTail18)

private theorem mapTail17 :
    ((src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))).map exchangeRecord = (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))) := by
  rw [List.map_append, transform17, mapTail18]

private theorem decodeTail16 :
    textRecords 41 ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))) = (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))) := by
  exact (textRecords_append 41 "82837a8305b084437a85067a" ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode16 decodeTail17)

private theorem mapTail16 :
    ((src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))).map exchangeRecord = (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))) := by
  rw [List.map_append, transform16, mapTail17]

private theorem decodeTail15 :
    textRecords 41 ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))) = (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))) := by
  exact (textRecords_append 41 "7ba8597cd87a7d686e7db098" ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode15 decodeTail16)

private theorem mapTail15 :
    ((src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))).map exchangeRecord = (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))) := by
  rw [List.map_append, transform15, mapTail16]

private theorem decodeTail14 :
    textRecords 41 ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))) = (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))) := by
  exact (textRecords_append 41 "49217e76f08f77988f7b7059" ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode14 decodeTail15)

private theorem mapTail14 :
    ((src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))).map exchangeRecord = (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))) := by
  rw [List.map_append, transform14, mapTail15]

private theorem decodeTail13 :
    textRecords 41 ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))) = (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))) := by
  exact (textRecords_append 41 "48648d488a75489184490c8d" ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode13 decodeTail14)

private theorem mapTail13 :
    ((src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))).map exchangeRecord = (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))) := by
  rw [List.map_append, transform13, mapTail14]

private theorem decodeTail12 :
    textRecords 41 ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))) = (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))) := by
  exact (textRecords_append 41 "450a7b45117548497e485275" ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode12 decodeTail13)

private theorem mapTail12 :
    ((src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))).map exchangeRecord = (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))) := by
  rw [List.map_append, transform12, mapTail13]

private theorem decodeTail11 :
    textRecords 41 ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))) = (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))) := by
  exact (textRecords_append 41 "44548d44627b448c8d44a175" ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode11 decodeTail12)

private theorem mapTail11 :
    ((src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))).map exchangeRecord = (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))))) := by
  rw [List.map_append, transform11, mapTail12]

private theorem decodeTail10 :
    textRecords 41 ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))) = (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))) := by
  exact (textRecords_append 41 "42a28d43098d43128d432466" ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode10 decodeTail11)

private theorem mapTail10 :
    ((src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))).map exchangeRecord = (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))) := by
  rw [List.map_append, transform10, mapTail11]

private theorem decodeTail9 :
    textRecords 41 ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))) = (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))) := by
  exact (textRecords_append 41 "29118d424c6642618d4294b4" ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode9 decodeTail10)

private theorem mapTail9 :
    ((src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))).map exchangeRecord = (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))))))) := by
  rw [List.map_append, transform9, mapTail10]

private theorem decodeTail8 :
    textRecords 41 ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))) = (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "28628d288c8d28a18d290a8d" ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode8 decodeTail9)

private theorem mapTail8 :
    ((src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))).map exchangeRecord = (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))))) := by
  rw [List.map_append, transform8, mapTail9]

private theorem decodeTail7 :
    textRecords 41 ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))) = (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "249188250c7e25217e28548d" ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode7 decodeTail8)

private theorem mapTail7 :
    ((src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))).map exchangeRecord = (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))))))))) := by
  rw [List.map_append, transform7, mapTail8]

private theorem decodeTail6 :
    textRecords 41 ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))) = (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "24497a24528824647e248a88" ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode6 decodeTail7)

private theorem mapTail6 :
    ((src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))).map exchangeRecord = (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))))))) := by
  rw [List.map_append, transform6, mapTail7]

private theorem decodeTail5 :
    textRecords 41 ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))))) = (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "22929a22a466231466232266" ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode5 decodeTail6)

private theorem mapTail5 :
    ((src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))).map exchangeRecord = (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))))))))))) := by
  rw [List.map_append, transform5, mapTail6]

private theorem decodeTail4 :
    textRecords 41 ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))))) = (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "18a284190984191284192478" ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode4 decodeTail5)

private theorem mapTail4 :
    ((src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))))).map exchangeRecord = (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))))))))) := by
  rw [List.map_append, transform4, mapTail5]

private theorem decodeTail3 :
    textRecords 41 ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))))))) = (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "15228a184c8a186184189454" ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode3 decodeTail4)

private theorem mapTail3 :
    ((src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))))).map exchangeRecord = (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))))))))))))) := by
  rw [List.map_append, transform3, mapTail4]

private theorem decodeTail2 :
    textRecords 41 ("14898614927614a484151484" ++ ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))))))) = (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "14898614927614a484151484" ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode2 decodeTail3)

private theorem mapTail2 :
    ((src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))))))).map exchangeRecord = (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))))))))))) := by
  rw [List.map_append, transform2, mapTail3]

private theorem decodeTail1 :
    textRecords 41 ("12918c130c84132154145186" ++ ("14898614927614a484151484" ++ ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))))))))) = (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "12918c130c84132154145186" ("14898614927614a484151484" ++ ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode1 decodeTail2)

private theorem mapTail1 :
    ((src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))))))).map exchangeRecord = (dst1 ++ (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ [])))))))))))))))))))))))))))))))) := by
  rw [List.map_append, transform1, mapTail2]

private theorem decodeTail0 :
    textRecords 41 ("124976125286126484128a86" ++ ("12918c130c84132154145186" ++ ("14898614927614a484151484" ++ ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))))))))) = (src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))))))) := by
  exact (textRecords_append 41 "124976125286126484128a86" ("12918c130c84132154145186" ++ ("14898614927614a484151484" ++ ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ "")))))))))))))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode0 decodeTail1)

private theorem mapTail0 :
    ((src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))))))))).map exchangeRecord = (dst0 ++ (dst1 ++ (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))))))))))))) := by
  rw [List.map_append, transform0, mapTail1]

def records : List (ℕ × ℤ) := [(2691657, -10), (2691666, 6), (2691684, 4), (2691722, 6), (2691729, 12), (2691852, 4), (2691873, -44), (2692177, 6), (2692233, 6), (2692242, -10), (2692260, 4), (2692372, 4), (2692386, 10), (2693196, 10), (2693217, 4), (2693268, -44), (2693282, 4), (2693385, 4), (2693394, 4), (2693412, -8), (2695826, 26), (2695844, -26), (2695956, -26), (2695970, -26), (2696265, -6), (2696274, 8), (2696292, -2), (2696330, 8), (2696337, 8), (2696460, -2), (2696481, -2), (2697300, 13), (2697314, 13), (2697356, 13), (2697377, 13), (2697482, 13), (2697489, 13), (2703948, -26), (2703969, 13), (2704020, 52), (2704034, 13), (2704137, 13), (2704146, 13), (2704164, -26), (2704468, 13), (2704482, -5), (2704524, 13), (2704545, -11), (2704650, -5), (2704657, -11), (2705481, -2), (2705490, -11), (2705508, 13), (2705546, -11), (2705553, 4), (2705676, 13), (2705697, -2), (2717424, 15), (2717592, 15), (2718576, -39), (2718632, -39), (2718936, -6), (2719080, -18), (2719152, 24), (2720387, -6), (2720517, 48), (2720835, -6), (2721030, -6), (2721861, 6), (2721926, -48), (2733770, -5), (2733777, -5), (2733900, 11), (2733921, 11), (2733972, 13), (2733986, 13), (2734796, -13), (2734817, -13), (2734922, 13), (2734929, 13), (2734985, 26), (2734994, 26), (2735012, -52), (2735316, -11), (2735330, -11), (2735433, 2), (2735442, 2), (2735460, -4), (2735498, 13), (2735505, 13), (2741964, -13), (2741985, 2), (2742090, -5), (2742097, -11), (2742153, -13), (2742162, -13), (2742180, 26), (2742986, -11), (2742993, 4), (2743116, -13), (2743137, 11), (2743188, 52), (2743202, 13), (2743497, 2), (2743506, 11), (2743524, -13), (2743636, 13), (2743650, -5), (2743692, 26), (2743713, -13), (2746068, 13), (2746082, -2), (2746185, 11), (2746194, 2), (2746212, -13), (2746250, 4), (2746257, -11), (2747081, -13), (2747090, -13), (2747108, 26), (2747220, -26), (2747234, 13), (2747276, -52), (2747297, -13), (2747594, -11), (2747601, -5), (2747724, -13), (2747745, 5), (2747796, 13), (2747810, -11)]
def mapped : List (ℕ × ℤ) := [(3281481, -10), (3281508, 6), (3281490, 4), (3281676, 6), (3281697, 12), (3281546, 4), (3281553, -44), (3283041, 6), (3283209, 6), (3283236, -10), (3283218, 4), (3283106, 4), (3283092, 10), (3281994, 10), (3282001, 4), (3282210, -44), (3282196, 4), (3282057, 4), (3282084, 4), (3282066, -8), (3293988, 26), (3293970, -26), (3293858, -26), (3293844, -26), (3295305, -6), (3295332, 8), (3295314, -2), (3295500, 8), (3295521, 8), (3295370, -2), (3295377, -2), (3294306, 13), (3294292, 13), (3294474, 13), (3294481, 13), (3294348, 13), (3294369, 13), (3285578, -26), (3285585, 13), (3285794, 52), (3285780, 13), (3285641, 13), (3285668, 13), (3285650, -26), (3287138, 13), (3287124, -5), (3287306, 13), (3287313, -11), (3287180, -5), (3287201, -11), (3286089, -2), (3286116, -11), (3286098, 13), (3286284, -11), (3286305, 4), (3286154, 13), (3286161, -2), (3308400, 15), (3308456, 15), (3307248, -39), (3307416, -39), (3308904, -6), (3308760, -18), (3308976, 24), (3310341, -6), (3310211, 48), (3311685, -6), (3311750, 6), (3310659, 6), (3310854, 48), (3332940, -5), (3332961, -5), (3332810, 11), (3332817, 11), (3333026, -13), (3333012, -13), (3331914, -13), (3331921, -13), (3331788, 13), (3331809, 13), (3331977, -26), (3332004, -26), (3331986, 52), (3333474, 11), (3333460, 11), (3333321, -2), (3333348, -2), (3333330, 4), (3333516, 13), (3333537, 13), (3324746, -13), (3324753, 2), (3324620, -5), (3324641, -11), (3324809, 13), (3324836, 13), (3324818, -26), (3323724, -11), (3323745, 4), (3323594, -13), (3323601, 11), (3323810, -52), (3323796, -13), (3325257, -2), (3325284, -11), (3325266, 13), (3325154, -13), (3325140, 5), (3325322, 26), (3325329, -13), (3337058, -13), (3337044, 2), (3336905, -11), (3336932, -2), (3336914, 13), (3337100, 4), (3337121, -11), (3336009, 13), (3336036, 13), (3336018, -26), (3335906, 26), (3335892, -13), (3336074, -52), (3336081, -13), (3337548, -11), (3337569, -5), (3337418, -13), (3337425, 5), (3337634, -13), (3337620, 11)]

theorem source_eq : colorSourceBlock 41 = records := by
  change textRecords 41 (seedBlocks[41]?.getD "") = records
  calc
    _ = textRecords 41 ("124976125286126484128a86" ++ ("12918c130c84132154145186" ++ ("14898614927614a484151484" ++ ("15228a184c8a186184189454" ++ ("18a284190984191284192478" ++ ("22929a22a466231466232266" ++ ("24497a24528824647e248a88" ++ ("249188250c7e25217e28548d" ++ ("28628d288c8d28a18d290a8d" ++ ("29118d424c6642618d4294b4" ++ ("42a28d43098d43128d432466" ++ ("44548d44627b448c8d44a175" ++ ("450a7b45117548497e485275" ++ ("48648d488a75489184490c8d" ++ ("49217e76f08f77988f7b7059" ++ ("7ba8597cd87a7d686e7db098" ++ ("82837a8305b084437a85067a" ++ ("884586888650b6ca7bb6d17b" ++ ("b74c8bb7618bb7948db7a28d" ++ ("bacc73bae173bb4a8dbb518d" ++ ("bb899abb929abba44cbcd475" ++ ("bce275bd4982bd5282bd647c" ++ ("bd8a8dbd918dd6cc73d6e182" ++ ("d74a7bd75175d78973d79273" ++ ("d7a49adaca75dad184db4c73" ++ ("db618bdb94b4dba28ddcc982" ++ ("dcd28bdce473dd548ddd627b" ++ ("dd8c9adda173e6d48de6e27e" ++ ("e7498be75282e76473e78a84" ++ ("e79175eac973ead273eae49a" ++ ("eb5466eb628deb8c4ceba173" ++ ("ecca75ecd17bed4c73ed6185" ++ ("ed948deda275" ++ ""))))))))))))))))))))))))))))))))) :=
      congrArg (textRecords 41) (by decide +kernel)
    _ = (src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ []))))))))))))))))))))))))))))))))) := decodeTail0
    _ = _ := rfl

#print axioms source_eq

theorem map_eq : records.map exchangeRecord = mapped := by
  calc
    _ = ((src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ (src22 ++ (src23 ++ (src24 ++ (src25 ++ (src26 ++ (src27 ++ (src28 ++ (src29 ++ (src30 ++ (src31 ++ (src32 ++ [])))))))))))))))))))))))))))))))))).map exchangeRecord := rfl
    _ = (dst0 ++ (dst1 ++ (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ (dst22 ++ (dst23 ++ (dst24 ++ (dst25 ++ (dst26 ++ (dst27 ++ (dst28 ++ (dst29 ++ (dst30 ++ (dst31 ++ (dst32 ++ []))))))))))))))))))))))))))))))))) := mapTail0
    _ = _ := rfl

#print axioms map_eq

private theorem bounded_check : (records.all fun r => decide (r.1 < 2 ^ 24)) = true := by
  decide +kernel

theorem source_bounded : ∀ r ∈ records, r.1 < 2 ^ 24 :=
  fun r hr => of_decide_eq_true ((List.all_eq_true.mp bounded_check) r hr)

#print axioms source_bounded

end FCP.BFSSFixed52ExchangeChunks.B041
