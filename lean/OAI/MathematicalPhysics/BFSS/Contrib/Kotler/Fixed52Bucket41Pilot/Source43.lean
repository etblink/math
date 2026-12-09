import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.Bucket41Real7
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def s43_0raw : String := "0245a702865904466e04856805037a08838f09057136d47e36e28d37498b"
def s43_0records : List OccupationRecord := [
  (2818629, 39), (2818694, -39), (2819142, -18), (2819205, -24), (2819331, -6),
  (2820227, 15), (2820357, -15), (2832084, -2), (2832098, 13), (2832201, 11)
]

theorem s43_0eq : decodedGlobal 43 s43_0raw = s43_0records := by
  decide +kernel

#print axioms s43_0eq

def s43_1raw : String := "375282376473378a753791843ac9733ad2733ae49a3b548d3b62663b8c73"
def s43_1records : List OccupationRecord := [
  (2832210, 2), (2832228, -13), (2832266, -11), (2832273, 4), (2833097, -13),
  (2833106, -13), (2833124, 26), (2833236, 13), (2833250, -26), (2833292, -13)
]

theorem s43_1eq : decodedGlobal 43 s43_1raw = s43_1records := by
  decide +kernel

#print axioms s43_1eq

def s43_2raw : String := "3ba14c3cca7b3cd1753d4c853d61733d94753da28d56c97c56d27c56e488"
def s43_2records : List OccupationRecord := [
  (2833313, -52), (2833610, -5), (2833617, -11), (2833740, 5), (2833761, -13),
  (2833812, -11), (2833826, 13), (2840265, -4), (2840274, -4), (2840292, 8)
]

theorem s43_2eq : decodedGlobal 43 s43_2raw = s43_2records := by
  decide +kernel

#print axioms s43_2eq

def s43_3raw : String := "57548457628a578c7c57a1ac5ad4545ae2845b497a5b528a5b647c5b8a86"
def s43_3records : List OccupationRecord := [
  (2840404, 4), (2840418, 10), (2840460, -4), (2840481, 44), (2841300, -44),
  (2841314, 4), (2841417, -6), (2841426, 10), (2841444, -4), (2841482, 6)
]

theorem s43_3eq : decodedGlobal 43 s43_3raw = s43_3records := by
  decide +kernel

#print axioms s43_3eq

def s43_4raw : String := "5b918c5ccc765ce17c5d51865d898a5d927a5da47c66ca8d66d18d674c73"
def s43_4records : List OccupationRecord := [
  (2841489, 12), (2841804, -10), (2841825, -4), (2841937, 6), (2841993, 10),
  (2842002, -6), (2842020, -4), (2844362, 13), (2844369, 13), (2844492, -13)
]

theorem s43_4eq : decodedGlobal 43 s43_4raw = s43_4records := by
  decide +kernel

#print axioms s43_4eq

def s43_5raw : String := "67617367948d67a28d6acc9a6ae19a6b89666ba49a6cd47e6ce27e6d4978"
def s43_5records : List OccupationRecord := [
  (2844513, -13), (2844564, 13), (2844578, 13), (2845388, 26), (2845409, 26),
  (2845577, -26), (2845604, 26), (2845908, -2), (2845922, -2), (2846025, -8)
]

theorem s43_5eq : decodedGlobal 43 s43_5raw = s43_5records := by
  decide +kernel

#print axioms s43_5eq

def s43_6raw : String := "6d52866d64826d8a886d918896c5719743869ac3719b45689b86a79d4692"
def s43_6records : List OccupationRecord := [
  (2846034, 6), (2846052, 2), (2846090, 8), (2846097, 8), (2856645, -15),
  (2856771, 6), (2857667, -15), (2857797, -24), (2857862, 39), (2858310, 18)
]

theorem s43_6eq : decodedGlobal 43 s43_6raw = s43_6records := by
  decide +kernel

#print axioms s43_6eq

def s43_7raw : String := "9d85a7a6c68fa7838fab4659ab8559acc37aad456ead8698c74686c785b0"
def s43_7records : List OccupationRecord := [
  (2858373, 39), (2860742, 15), (2860931, 15), (2861894, -39), (2861957, -39),
  (2862275, -6), (2862405, -18), (2862470, 24), (2869062, 6), (2869125, 48)
]

theorem s43_7eq : decodedGlobal 43 s43_7raw = s43_7records := by
  decide +kernel

#print axioms s43_7eq

def s43_8raw : String := "cac6b0cb8386ccc586cd4386ffca95ffd195"
def s43_8records : List OccupationRecord := [
  (2869958, 48), (2870147, 6), (2870469, 6), (2870595, 6), (2883530, 21),
  (2883537, 21)
]

theorem s43_8eq : decodedGlobal 43 s43_8raw = s43_8records := by
  decide +kernel

#print axioms s43_8eq

def s43_8rawTail : String := s43_8raw
def s43_8recordTail : List OccupationRecord := s43_8records

theorem s43_8tail_eq : decodedGlobal 43 s43_8rawTail = s43_8recordTail := s43_8eq

#print axioms s43_8tail_eq

def s43_7rawTail : String := s43_7raw ++ s43_8rawTail
def s43_7recordTail : List OccupationRecord := s43_7records ++ s43_8recordTail

theorem s43_7tail_eq : decodedGlobal 43 s43_7rawTail = s43_7recordTail := by
  exact (decodedGlobal_append 43 s43_7raw s43_8rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_7eq s43_8tail_eq)

#print axioms s43_7tail_eq

def s43_6rawTail : String := s43_6raw ++ s43_7rawTail
def s43_6recordTail : List OccupationRecord := s43_6records ++ s43_7recordTail

theorem s43_6tail_eq : decodedGlobal 43 s43_6rawTail = s43_6recordTail := by
  exact (decodedGlobal_append 43 s43_6raw s43_7rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_6eq s43_7tail_eq)

#print axioms s43_6tail_eq

def s43_5rawTail : String := s43_5raw ++ s43_6rawTail
def s43_5recordTail : List OccupationRecord := s43_5records ++ s43_6recordTail

theorem s43_5tail_eq : decodedGlobal 43 s43_5rawTail = s43_5recordTail := by
  exact (decodedGlobal_append 43 s43_5raw s43_6rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_5eq s43_6tail_eq)

#print axioms s43_5tail_eq

def s43_4rawTail : String := s43_4raw ++ s43_5rawTail
def s43_4recordTail : List OccupationRecord := s43_4records ++ s43_5recordTail

theorem s43_4tail_eq : decodedGlobal 43 s43_4rawTail = s43_4recordTail := by
  exact (decodedGlobal_append 43 s43_4raw s43_5rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_4eq s43_5tail_eq)

#print axioms s43_4tail_eq

def s43_3rawTail : String := s43_3raw ++ s43_4rawTail
def s43_3recordTail : List OccupationRecord := s43_3records ++ s43_4recordTail

theorem s43_3tail_eq : decodedGlobal 43 s43_3rawTail = s43_3recordTail := by
  exact (decodedGlobal_append 43 s43_3raw s43_4rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_3eq s43_4tail_eq)

#print axioms s43_3tail_eq

def s43_2rawTail : String := s43_2raw ++ s43_3rawTail
def s43_2recordTail : List OccupationRecord := s43_2records ++ s43_3recordTail

theorem s43_2tail_eq : decodedGlobal 43 s43_2rawTail = s43_2recordTail := by
  exact (decodedGlobal_append 43 s43_2raw s43_3rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_2eq s43_3tail_eq)

#print axioms s43_2tail_eq

def s43_1rawTail : String := s43_1raw ++ s43_2rawTail
def s43_1recordTail : List OccupationRecord := s43_1records ++ s43_2recordTail

theorem s43_1tail_eq : decodedGlobal 43 s43_1rawTail = s43_1recordTail := by
  exact (decodedGlobal_append 43 s43_1raw s43_2rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_1eq s43_2tail_eq)

#print axioms s43_1tail_eq

def s43_0rawTail : String := s43_0raw ++ s43_1rawTail
def s43_0recordTail : List OccupationRecord := s43_0records ++ s43_1recordTail

theorem s43_0tail_eq : decodedGlobal 43 s43_0rawTail = s43_0recordTail := by
  exact (decodedGlobal_append 43 s43_0raw s43_1rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s43_0eq s43_1tail_eq)

#print axioms s43_0tail_eq

theorem source43_raw : (seedBlocks[43]?.getD "") = s43_0rawTail := by
  decide +kernel

#print axioms source43_raw

def source43 : List OccupationRecord := s43_0recordTail

theorem source43_eq : globalBlockRecords 43 = source43 :=
  (decodedGlobal_source 43).trans
    ((congrArg (decodedGlobal 43) source43_raw).trans s43_0tail_eq)

#print axioms source43_eq

end FCP.BFSSFixed52.Bucket41Real7
