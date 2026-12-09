import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.Bucket41Real7
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def s40_0raw : String := "000a9500119532987a3328b034587a35307a38688638b05052706852a859"
def s40_0records : List OccupationRecord := [
  (2621450, 21), (2621457, 21), (2634392, -6), (2634536, 48), (2634840, -6),
  (2635056, -6), (2635880, 6), (2635952, -48), (2642544, -24), (2642600, -39)
]

theorem s40_0eq : decodedGlobal 40 s40_0raw = s40_0records := by
  decide +kernel

#print axioms s40_0eq

def s40_1raw : String := "53187154686e54b0a75858865930716268a762b05964706e64a86865187a"
def s40_1records : List OccupationRecord := [
  (2642712, -15), (2643048, -18), (2643120, 39), (2644056, 6), (2644272, -15),
  (2646632, 39), (2646704, -39), (2647152, -18), (2647208, -24), (2647320, -6)
]

theorem s40_1eq : decodedGlobal 40 s40_1raw = s40_1records := by
  decide +kernel

#print axioms s40_1eq

def s40_2raw : String := "68988f692871924a8892518892899a92a46693148d93228d94498894527a"
def s40_2records : List OccupationRecord := [
  (2648216, 15), (2648360, -15), (2658890, 8), (2658897, 8), (2658953, 26),
  (2658980, -26), (2659092, 13), (2659106, 13), (2659401, 8), (2659410, -6)
]

theorem s40_2eq : decodedGlobal 40 s40_2raw = s40_2records := by
  decide +kernel

#print axioms s40_2eq

def s40_3raw : String := "94647e950c8d95218d98547e98627e988c6698a166990a8d99118da24976"
def s40_3records : List OccupationRecord := [
  (2659428, -2), (2659596, 13), (2659617, 13), (2660436, -2), (2660450, -2),
  (2660492, -26), (2660513, -26), (2660618, 13), (2660625, 13), (2662985, -10)
]

theorem s40_3eq : decodedGlobal 40 s40_3raw = s40_3records := by
  decide +kernel

#print axioms s40_3eq

def s40_4raw : String := "a25286a26484a28a8ca29186a30c54a32184a44a86a48986a49276a4a484"
def s40_4records : List OccupationRecord := [
  (2662994, 6), (2663012, 4), (2663050, 12), (2663057, 6), (2663180, -44),
  (2663201, 4), (2663498, 6), (2663561, 6), (2663570, -10), (2663588, 4)
]

theorem s40_4eq : decodedGlobal 40 s40_4raw = s40_4records := by
  decide +kernel

#print axioms s40_4eq

def s40_5raw : String := "a5148aa52284a84c84a8618aa89484a8a254a90984a91284a92478c2548d"
def s40_5records : List OccupationRecord := [
  (2663700, 10), (2663714, 4), (2664524, 4), (2664545, 10), (2664596, 4),
  (2664610, -44), (2664713, 4), (2664722, 4), (2664740, -8), (2671188, 13)
]

theorem s40_5eq : decodedGlobal 40 s40_5raw = s40_5records := by
  decide +kernel

#print axioms s40_5eq

def s40_6raw : String := "c26275c28cb4c2a18dc30a84c31175c44c8dc4617bc49466c4a28dc50975"
def s40_6records : List OccupationRecord := [
  (2671202, -11), (2671244, 52), (2671265, 13), (2671370, 4), (2671377, -11),
  (2671692, 13), (2671713, -5), (2671764, -26), (2671778, 13), (2671881, -11)
]

theorem s40_6eq : decodedGlobal 40 s40_6raw = s40_6records := by
  decide +kernel

#print axioms s40_6eq

def s40_7raw : String := "c5127ec5248dc84a75c8517bc8898dc8928dc8a466c9148dc9227ef6e871"
def s40_7records : List OccupationRecord := [
  (2671890, -2), (2671908, 13), (2672714, -11), (2672721, -5), (2672777, 13),
  (2672786, 13), (2672804, -26), (2672916, 13), (2672930, -2), (2684648, -15)
]

theorem s40_7eq : decodedGlobal 40 s40_7raw = s40_7records := by
  decide +kernel

#print axioms s40_7eq

def s40_8raw : String := "f75886fad871fb6868fbb0a7fd7092fda8a7"
def s40_8records : List OccupationRecord := [
  (2684760, 6), (2685656, -15), (2685800, -24), (2685872, 39), (2686320, 18),
  (2686376, 39)
]

theorem s40_8eq : decodedGlobal 40 s40_8raw = s40_8records := by
  decide +kernel

#print axioms s40_8eq

def s40_8rawTail : String := s40_8raw
def s40_8recordTail : List OccupationRecord := s40_8records

theorem s40_8tail_eq : decodedGlobal 40 s40_8rawTail = s40_8recordTail := s40_8eq

#print axioms s40_8tail_eq

def s40_7rawTail : String := s40_7raw ++ s40_8rawTail
def s40_7recordTail : List OccupationRecord := s40_7records ++ s40_8recordTail

theorem s40_7tail_eq : decodedGlobal 40 s40_7rawTail = s40_7recordTail := by
  exact (decodedGlobal_append 40 s40_7raw s40_8rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_7eq s40_8tail_eq)

#print axioms s40_7tail_eq

def s40_6rawTail : String := s40_6raw ++ s40_7rawTail
def s40_6recordTail : List OccupationRecord := s40_6records ++ s40_7recordTail

theorem s40_6tail_eq : decodedGlobal 40 s40_6rawTail = s40_6recordTail := by
  exact (decodedGlobal_append 40 s40_6raw s40_7rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_6eq s40_7tail_eq)

#print axioms s40_6tail_eq

def s40_5rawTail : String := s40_5raw ++ s40_6rawTail
def s40_5recordTail : List OccupationRecord := s40_5records ++ s40_6recordTail

theorem s40_5tail_eq : decodedGlobal 40 s40_5rawTail = s40_5recordTail := by
  exact (decodedGlobal_append 40 s40_5raw s40_6rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_5eq s40_6tail_eq)

#print axioms s40_5tail_eq

def s40_4rawTail : String := s40_4raw ++ s40_5rawTail
def s40_4recordTail : List OccupationRecord := s40_4records ++ s40_5recordTail

theorem s40_4tail_eq : decodedGlobal 40 s40_4rawTail = s40_4recordTail := by
  exact (decodedGlobal_append 40 s40_4raw s40_5rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_4eq s40_5tail_eq)

#print axioms s40_4tail_eq

def s40_3rawTail : String := s40_3raw ++ s40_4rawTail
def s40_3recordTail : List OccupationRecord := s40_3records ++ s40_4recordTail

theorem s40_3tail_eq : decodedGlobal 40 s40_3rawTail = s40_3recordTail := by
  exact (decodedGlobal_append 40 s40_3raw s40_4rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_3eq s40_4tail_eq)

#print axioms s40_3tail_eq

def s40_2rawTail : String := s40_2raw ++ s40_3rawTail
def s40_2recordTail : List OccupationRecord := s40_2records ++ s40_3recordTail

theorem s40_2tail_eq : decodedGlobal 40 s40_2rawTail = s40_2recordTail := by
  exact (decodedGlobal_append 40 s40_2raw s40_3rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_2eq s40_3tail_eq)

#print axioms s40_2tail_eq

def s40_1rawTail : String := s40_1raw ++ s40_2rawTail
def s40_1recordTail : List OccupationRecord := s40_1records ++ s40_2recordTail

theorem s40_1tail_eq : decodedGlobal 40 s40_1rawTail = s40_1recordTail := by
  exact (decodedGlobal_append 40 s40_1raw s40_2rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_1eq s40_2tail_eq)

#print axioms s40_1tail_eq

def s40_0rawTail : String := s40_0raw ++ s40_1rawTail
def s40_0recordTail : List OccupationRecord := s40_0records ++ s40_1recordTail

theorem s40_0tail_eq : decodedGlobal 40 s40_0rawTail = s40_0recordTail := by
  exact (decodedGlobal_append 40 s40_0raw s40_1rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s40_0eq s40_1tail_eq)

#print axioms s40_0tail_eq

theorem source40_raw : (seedBlocks[40]?.getD "") = s40_0rawTail := by
  decide +kernel

#print axioms source40_raw

def source40 : List OccupationRecord := s40_0recordTail

theorem source40_eq : globalBlockRecords 40 = source40 :=
  (decodedGlobal_source 40).trans
    ((congrArg (decodedGlobal 40) source40_raw).trans s40_0tail_eq)

#print axioms source40_eq

end FCP.BFSSFixed52.Bucket41Real7
