import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52OutputBucket

/-! Complete source-bound materialization of output bucket 0, real plane 7.
External literals are suggestions only: the decoder and every ordered row
are independently reduced by the kernel, with no donated equality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.Bucket0Real7
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def source0 : List OccupationRecord := [
  (0, -84), (38016, -42), (39168, -42), (41600, 21), (42048, 21),
  (49920, 21), (51264, 21)
]

theorem source0_eq : globalBlockRecords 0 = source0 := by
  decide +kernel

#print axioms source0_eq

def source1 : List OccupationRecord := [
  (70272, 21), (70720, 21), (74304, -42), (76032, -42), (83200, 21),
  (84096, 21), (113472, -42), (114048, -42), (120640, 21), (121536, 21),
  (124800, 21), (126144, 21)
]

theorem source1_eq : globalBlockRecords 1 = source1 := by
  decide +kernel

#print axioms source1_eq

def source2 : List OccupationRecord := [
  (135936, 21), (137280, 21), (140544, 21), (141440, 21), (148032, -42),
  (148608, -42), (177984, 21), (178880, 21), (186048, -42), (187776, -42),
  (191360, 21), (191808, 21)
]

theorem source2_eq : globalBlockRecords 2 = source2 := by
  decide +kernel

#print axioms source2_eq

def source4 : List OccupationRecord := [
  (267280, 42), (268320, 42), (270864, -21), (271368, -21), (279072, -21),
  (280584, -21), (295938, -42), (296964, -42), (308808, -18), (308880, -6),
  (309024, 24), (309920, -15), (310032, -15), (310368, -39), (310536, -39),
  (317088, -15), (317200, -15), (318024, -18), (318096, 24), (318240, -6),
  (318544, 39), (318600, 39), (321120, 24), (321288, 24), (322128, -24),
  (322184, -24), (322632, -48), (322704, 24), (322848, 24)
]

theorem source4_eq : globalBlockRecords 4 = source4 := by
  decide +kernel

#print axioms source4_eq

def source8 : List OccupationRecord := [
  (528912, -21), (529416, -21), (533000, 42), (534560, 42), (541728, -21),
  (542736, -21), (557570, 21), (558081, 21), (570960, -6), (571016, -6),
  (572000, 6), (572168, 48), (572576, -48), (572688, -6), (579168, 6),
  (579336, -15), (580176, -18), (580232, -39), (580680, -24), (580752, 39),
  (580896, -15), (583328, 15), (583440, -6), (584264, 39), (584336, -24),
  (584480, -15), (584784, -18), (584840, -39)
]

theorem source8_eq : globalBlockRecords 8 = source8 := by
  decide +kernel

#print axioms source8_eq

def source16 : List OccupationRecord := [
  (1053216, -21), (1054728, -21), (1057824, -21), (1058832, -21), (1065480, 42),
  (1066000, 42), (1081860, 21), (1083393, 21), (1095264, -18), (1095432, -39),
  (1096272, 6), (1096328, -15), (1096776, 24), (1096848, 15), (1096992, -39),
  (1103440, 6), (1103496, 48), (1104480, -6), (1104648, -6), (1105056, 6),
  (1105168, 48), (1107528, -39), (1107600, 15), (1107744, 24), (1108640, 6),
  (1108752, -15), (1109088, -18), (1109256, -39)
]

theorem source16_eq : globalBlockRecords 16 = source16 := by
  decide +kernel

#print axioms source16_eq

def source32 : List OccupationRecord := [
  (2101392, -42), (2101536, -42), (2105424, 21), (2105480, 21), (2113632, 21),
  (2113800, 21), (2130050, 42), (2130180, 42), (2142920, -18), (2143136, -39),
  (2143440, -6), (2143584, -15), (2144480, 24), (2144592, -15), (2144648, -39),
  (2151240, -18), (2151312, 39), (2151648, -15), (2151760, 24), (2151816, 39),
  (2152656, -15), (2152800, -6), (2155232, 24), (2155344, -24), (2155400, -48),
  (2155848, -24), (2155920, 24), (2156744, 24), (2156960, 24)
]

theorem source32_eq : globalBlockRecords 32 = source32 := by
  decide +kernel

#print axioms source32_eq

def source64 : List OccupationRecord := [
  (4198480, 21), (4198536, 21), (4202568, -42), (4202784, -42), (4210848, 21),
  (4210960, 21), (4227138, -21), (4227201, -21), (4240080, -6), (4240224, 6),
  (4240584, -6), (4240800, -48), (4241736, 48), (4241808, -6), (4248288, 6),
  (4248400, -18), (4248456, -24), (4248904, -39), (4248976, 39), (4249800, -15),
  (4250016, -15), (4252488, 39), (4252560, -18), (4252896, 15), (4253008, -24),
  (4253064, -39), (4253904, -6), (4254048, -15)
]

theorem source64_eq : globalBlockRecords 64 = source64 := by
  decide +kernel

#print axioms source64_eq

def source128 : List OccupationRecord := [
  (8392800, 21), (8392968, 21), (8396960, 21), (8397072, 21), (8405064, -42),
  (8405136, -42), (8421444, -21), (8421633, -21), (8434400, -18), (8434512, 6),
  (8434568, 24), (8435016, -15), (8435088, 15), (8435912, -39), (8436128, -39),
  (8442576, 6), (8442720, -6), (8443080, 48), (8443296, 6), (8444232, -6),
  (8444304, 48), (8446664, -39), (8446880, -18), (8447184, 15), (8447328, 6),
  (8448224, 24), (8448336, -15), (8448392, -39)
]

theorem source128_eq : globalBlockRecords 128 = source128 := by
  decide +kernel

#print axioms source128_eq

def row00 : List (ℕ × ℤ) := [
  (4097, 84), (33921, 42), (35073, 42), (45697, -21), (46145, -21),
  (54017, -21), (55361, -21)
]

theorem row00_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (0,0) 0)) 7 (0,0)
      (phaseReal (residualPhase 7 (0,0))) = row00 := by
  have hs : sourceBucket 7 (0,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row00_eq

def row01 : List (ℕ × ℤ) := [
  (4097, -84), (33921, 42), (35073, 42), (45697, 21), (46145, 21),
  (54017, 21), (55361, 21)
]

theorem row01_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (0,1) 0)) 7 (0,1)
      (phaseReal (residualPhase 7 (0,1))) = row01 := by
  have hs : sourceBucket 7 (0,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row01_eq

def row02 : List (ℕ × ℤ) := [
  (8194, 84), (46210, -42), (47362, -42), (33410, -21), (33858, -21),
  (58114, -21), (59458, -21)
]

theorem row02_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (1,0) 0)) 7 (1,0)
      (phaseReal (residualPhase 7 (1,0))) = row02 := by
  have hs : sourceBucket 7 (1,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row02_eq

def row03 : List (ℕ × ℤ) := [
  (8194, -84), (46210, 42), (47362, 42), (33410, -21), (33858, -21),
  (58114, 21), (59458, 21)
]

theorem row03_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (1,1) 0)) 7 (1,1)
      (phaseReal (residualPhase 7 (1,1))) = row03 := by
  have hs : sourceBucket 7 (1,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row03_eq

def row04 : List (ℕ × ℤ) := [
  (16388, 84), (54404, -42), (55556, -42), (57988, 21), (58436, 21),
  (33540, -21), (34884, -21)
]

theorem row04_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (2,0) 0)) 7 (2,0)
      (phaseReal (residualPhase 7 (2,0))) = row04 := by
  have hs : sourceBucket 7 (2,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row04_eq

def row05 : List (ℕ × ℤ) := [
  (16388, -84), (54404, 42), (55556, 42), (57988, -21), (58436, -21),
  (33540, -21), (34884, -21)
]

theorem row05_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (2,1) 0)) 7 (2,1)
      (phaseReal (residualPhase 7 (2,1))) = row05 := by
  have hs : sourceBucket 7 (2,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row05_eq

def row06 : List (ℕ × ℤ) := [
  (32776, 84), (5256, -42), (6408, -42), (8840, 21), (9288, 21),
  (17160, 21), (18504, 21)
]

theorem row06_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (3,0) 0)) 7 (3,0)
      (phaseReal (residualPhase 7 (3,0))) = row06 := by
  have hs : sourceBucket 7 (3,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row06_eq

def row07 : List (ℕ × ℤ) := [
  (32776, -84), (5256, -42), (6408, -42), (8840, 21), (9288, 21),
  (17160, 21), (18504, 21)
]

theorem row07_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (3,1) 0)) 7 (3,1)
      (phaseReal (residualPhase 7 (3,1))) = row07 := by
  have hs : sourceBucket 7 (3,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row07_eq

def row08 : List (ℕ × ℤ) := [
  (4752, 21), (5200, 21), (8784, -42), (10512, -42), (17680, 21),
  (18576, 21), (47952, -42), (48528, -42), (55120, 21), (56016, 21),
  (59280, 21), (60624, 21)
]

theorem row08_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (4,0) 0)) 7 (4,0)
      (phaseReal (residualPhase 7 (4,0))) = row08 := by
  have hs : sourceBucket 7 (4,0) 0 = 1 := by decide +kernel
  rw [hs, source1_eq]
  decide +kernel

#print axioms row08_eq

def row09 : List (ℕ × ℤ) := [
  (4752, 21), (5200, 21), (8784, -42), (10512, -42), (17680, 21),
  (18576, 21), (47952, -42), (48528, -42), (55120, 21), (56016, 21),
  (59280, 21), (60624, 21)
]

theorem row09_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (4,1) 0)) 7 (4,1)
      (phaseReal (residualPhase 7 (4,1))) = row09 := by
  have hs : sourceBucket 7 (4,1) 0 = 1 := by decide +kernel
  rw [hs, source1_eq]
  decide +kernel

#print axioms row09_eq

def row10 : List (ℕ × ℤ) := [
  (4896, 21), (6240, 21), (9504, 21), (10400, 21), (16992, -42),
  (17568, -42), (46944, 21), (47840, 21), (55008, -42), (56736, -42),
  (60320, 21), (60768, 21)
]

theorem row10_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (5,0) 0)) 7 (5,0)
      (phaseReal (residualPhase 7 (5,0))) = row10 := by
  have hs : sourceBucket 7 (5,0) 0 = 2 := by decide +kernel
  rw [hs, source2_eq]
  decide +kernel

#print axioms row10_eq

def row11 : List (ℕ × ℤ) := [
  (4896, 21), (6240, 21), (9504, 21), (10400, 21), (16992, -42),
  (17568, -42), (46944, 21), (47840, 21), (55008, -42), (56736, -42),
  (60320, 21), (60768, 21)
]

theorem row11_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (5,1) 0)) 7 (5,1)
      (phaseReal (residualPhase 7 (5,1))) = row11 := by
  have hs : sourceBucket 7 (5,1) 0 = 2 := by decide +kernel
  rw [hs, source2_eq]
  decide +kernel

#print axioms row11_eq

def row12 : List (ℕ × ℤ) := [
  (5200, -42), (6240, -42), (8784, 21), (9288, 21), (16992, 21),
  (18504, 21), (33858, 42), (34884, 42), (46600, 18), (46800, 6),
  (46944, -24), (47840, 15), (47952, 15), (48160, 39), (48456, 39),
  (55008, 15), (55120, 15), (55816, 18), (56016, -24), (56160, 6),
  (56336, -39), (56520, -39), (58912, -24), (59208, -24), (59920, 24),
  (60104, 24), (60424, 48), (60624, -24), (60768, -24)
]

theorem row12_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (6,0) 0)) 7 (6,0)
      (phaseReal (residualPhase 7 (6,0))) = row12 := by
  have hs : sourceBucket 7 (6,0) 0 = 4 := by decide +kernel
  rw [hs, source4_eq]
  decide +kernel

#print axioms row12_eq

def row13 : List (ℕ × ℤ) := [
  (5200, -42), (6240, -42), (8784, 21), (9288, 21), (16992, 21),
  (18504, 21), (33858, 42), (34884, 42), (46600, -18), (46800, 6),
  (46944, -24), (47840, 15), (47952, 15), (48160, -39), (48456, 39),
  (55008, 15), (55120, 15), (55816, -18), (56016, -24), (56160, 6),
  (56336, 39), (56520, -39), (58912, 24), (59208, -24), (59920, -24),
  (60104, 24), (60424, -48), (60624, -24), (60768, -24)
]

theorem row13_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (6,1) 0)) 7 (6,1)
      (phaseReal (residualPhase 7 (6,1))) = row13 := by
  have hs : sourceBucket 7 (6,1) 0 = 4 := by decide +kernel
  rw [hs, source4_eq]
  decide +kernel

#print axioms row13_eq

def row14 : List (ℕ × ℤ) := [
  (4752, 21), (5256, 21), (8840, -42), (10400, -42), (17568, 21),
  (18576, 21), (33410, -21), (33921, -21), (46800, -6), (46600, 6),
  (47840, 6), (48008, -48), (48160, 48), (48528, 6), (55008, 6),
  (55176, 15), (56016, -18), (55816, 39), (56520, -24), (56336, -39),
  (56736, 15), (58912, -15), (59280, 6), (60104, 39), (59920, 24),
  (60320, 15), (60624, -18), (60424, 39)
]

theorem row14_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (7,0) 0)) 7 (7,0)
      (phaseReal (residualPhase 7 (7,0))) = row14 := by
  have hs : sourceBucket 7 (7,0) 0 = 8 := by decide +kernel
  rw [hs, source8_eq]
  decide +kernel

#print axioms row14_eq

def row15 : List (ℕ × ℤ) := [
  (4752, 21), (5256, 21), (8840, -42), (10400, -42), (17568, 21),
  (18576, 21), (33410, -21), (33921, -21), (46800, -6), (46600, -6),
  (47840, 6), (48008, -48), (48160, -48), (48528, 6), (55008, 6),
  (55176, 15), (56016, -18), (55816, -39), (56520, -24), (56336, 39),
  (56736, 15), (58912, 15), (59280, 6), (60104, 39), (59920, -24),
  (60320, 15), (60624, -18), (60424, -39)
]

theorem row15_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (7,1) 0)) 7 (7,1)
      (phaseReal (residualPhase 7 (7,1))) = row15 := by
  have hs : sourceBucket 7 (7,1) 0 = 8 := by decide +kernel
  rw [hs, source8_eq]
  decide +kernel

#print axioms row15_eq

def row16 : List (ℕ × ℤ) := [
  (4896, 21), (6408, 21), (9504, 21), (10512, 21), (17160, -42),
  (17680, -42), (33540, -21), (35073, -21), (46944, -18), (46600, 39),
  (47952, 6), (48008, -15), (48456, 24), (48528, 15), (48160, 39),
  (55120, 6), (55176, 48), (56160, -6), (55816, 6), (56736, 6),
  (56336, -48), (59208, -39), (59280, 15), (58912, -24), (60320, 6),
  (59920, 15), (60768, -18), (60424, 39)
]

theorem row16_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (8,0) 0)) 7 (8,0)
      (phaseReal (residualPhase 7 (8,0))) = row16 := by
  have hs : sourceBucket 7 (8,0) 0 = 16 := by decide +kernel
  rw [hs, source16_eq]
  decide +kernel

#print axioms row16_eq

def row17 : List (ℕ × ℤ) := [
  (4896, 21), (6408, 21), (9504, 21), (10512, 21), (17160, -42),
  (17680, -42), (33540, -21), (35073, -21), (46944, -18), (46600, -39),
  (47952, 6), (48008, -15), (48456, 24), (48528, 15), (48160, -39),
  (55120, 6), (55176, 48), (56160, -6), (55816, -6), (56736, 6),
  (56336, 48), (59208, -39), (59280, 15), (58912, 24), (60320, 6),
  (59920, -15), (60768, -18), (60424, -39)
]

theorem row17_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (8,1) 0)) 7 (8,1)
      (phaseReal (residualPhase 7 (8,1))) = row17 := by
  have hs : sourceBucket 7 (8,1) 0 = 16 := by decide +kernel
  rw [hs, source16_eq]
  decide +kernel

#print axioms row17_eq

def row18 : List (ℕ × ℤ) := [
  (4752, -42), (4896, -42), (8784, 21), (8840, 21), (16992, 21),
  (17160, 21), (33410, 42), (33540, 42), (45256, 18), (45472, 39),
  (46800, 6), (46944, 15), (47840, -24), (47952, 15), (48008, 39),
  (53576, 18), (53648, -39), (55008, 15), (55120, -24), (55176, -39),
  (56016, 15), (56160, 6), (57568, -24), (57680, 24), (57736, 48),
  (59208, 24), (59280, -24), (60104, -24), (60320, -24)
]

theorem row18_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (9,0) 0)) 7 (9,0)
      (phaseReal (residualPhase 7 (9,0))) = row18 := by
  have hs : sourceBucket 7 (9,0) 0 = 32 := by decide +kernel
  rw [hs, source32_eq]
  decide +kernel

#print axioms row18_eq

def row19 : List (ℕ × ℤ) := [
  (4752, -42), (4896, -42), (8784, 21), (8840, 21), (16992, 21),
  (17160, 21), (33410, 42), (33540, 42), (45256, -18), (45472, -39),
  (46800, 6), (46944, 15), (47840, -24), (47952, 15), (48008, 39),
  (53576, -18), (53648, 39), (55008, 15), (55120, -24), (55176, -39),
  (56016, 15), (56160, 6), (57568, 24), (57680, -24), (57736, -48),
  (59208, 24), (59280, -24), (60104, -24), (60320, -24)
]

theorem row19_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (9,1) 0)) 7 (9,1)
      (phaseReal (residualPhase 7 (9,1))) = row19 := by
  have hs : sourceBucket 7 (9,1) 0 = 32 := by decide +kernel
  rw [hs, source32_eq]
  decide +kernel

#print axioms row19_eq

def row20 : List (ℕ × ℤ) := [
  (5200, 21), (5256, 21), (9288, -42), (9504, -42), (17568, 21),
  (17680, 21), (33858, -21), (33921, -21), (46800, -6), (46944, 6),
  (45256, 6), (45472, 48), (48456, -48), (48528, 6), (55008, 6),
  (55120, -18), (55176, -24), (53576, 39), (53648, -39), (56520, 15),
  (56736, 15), (59208, 39), (59280, -18), (57568, -15), (57680, 24),
  (57736, 39), (60624, 6), (60768, 15)
]

theorem row20_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (10,0) 0)) 7 (10,0)
      (phaseReal (residualPhase 7 (10,0))) = row20 := by
  have hs : sourceBucket 7 (10,0) 0 = 64 := by decide +kernel
  rw [hs, source64_eq]
  decide +kernel

#print axioms row20_eq

def row21 : List (ℕ × ℤ) := [
  (5200, 21), (5256, 21), (9288, -42), (9504, -42), (17568, 21),
  (17680, 21), (33858, -21), (33921, -21), (46800, -6), (46944, 6),
  (45256, -6), (45472, -48), (48456, -48), (48528, 6), (55008, 6),
  (55120, -18), (55176, -24), (53576, -39), (53648, 39), (56520, 15),
  (56736, 15), (59208, 39), (59280, -18), (57568, 15), (57680, -24),
  (57736, -39), (60624, 6), (60768, 15)
]

theorem row21_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (10,1) 0)) 7 (10,1)
      (phaseReal (residualPhase 7 (10,1))) = row21 := by
  have hs : sourceBucket 7 (10,1) 0 = 64 := by decide +kernel
  rw [hs, source64_eq]
  decide +kernel

#print axioms row21_eq

def row22 : List (ℕ × ℤ) := [
  (6240, 21), (6408, 21), (10400, 21), (10512, 21), (18504, -42),
  (18576, -42), (34884, -21), (35073, -21), (47840, -18), (47952, 6),
  (48008, 24), (48456, -15), (48528, 15), (45256, 39), (45472, 39),
  (56016, 6), (56160, -6), (56520, 48), (56736, 6), (53576, 6),
  (53648, -48), (60104, -39), (60320, -18), (60624, 15), (60768, 6),
  (57568, -24), (57680, 15), (57736, 39)
]

theorem row22_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (11,0) 0)) 7 (11,0)
      (phaseReal (residualPhase 7 (11,0))) = row22 := by
  have hs : sourceBucket 7 (11,0) 0 = 128 := by decide +kernel
  rw [hs, source128_eq]
  decide +kernel

#print axioms row22_eq

def row23 : List (ℕ × ℤ) := [
  (6240, 21), (6408, 21), (10400, 21), (10512, 21), (18504, -42),
  (18576, -42), (34884, -21), (35073, -21), (47840, -18), (47952, 6),
  (48008, 24), (48456, -15), (48528, 15), (45256, -39), (45472, -39),
  (56016, 6), (56160, -6), (56520, 48), (56736, 6), (53576, -6),
  (53648, 48), (60104, -39), (60320, -18), (60624, 15), (60768, 6),
  (57568, 24), (57680, -15), (57736, -39)
]

theorem row23_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (11,1) 0)) 7 (11,1)
      (phaseReal (residualPhase 7 (11,1))) = row23 := by
  have hs : sourceBucket 7 (11,1) 0 = 128 := by decide +kernel
  rw [hs, source128_eq]
  decide +kernel

#print axioms row23_eq

def row24 : List (ℕ × ℤ) := [
  (4097, 84), (33921, 42), (35073, 42), (45697, -21), (46145, -21),
  (54017, -21), (55361, -21)
]

theorem row24_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (12,0) 0)) 7 (12,0)
      (phaseReal (residualPhase 7 (12,0))) = row24 := by
  have hs : sourceBucket 7 (12,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row24_eq

def row25 : List (ℕ × ℤ) := [
  (4097, -84), (33921, 42), (35073, 42), (45697, 21), (46145, 21),
  (54017, 21), (55361, 21)
]

theorem row25_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (12,1) 0)) 7 (12,1)
      (phaseReal (residualPhase 7 (12,1))) = row25 := by
  have hs : sourceBucket 7 (12,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row25_eq

def row26 : List (ℕ × ℤ) := [
  (8194, 84), (46210, -42), (47362, -42), (33410, -21), (33858, -21),
  (58114, -21), (59458, -21)
]

theorem row26_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (13,0) 0)) 7 (13,0)
      (phaseReal (residualPhase 7 (13,0))) = row26 := by
  have hs : sourceBucket 7 (13,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row26_eq

def row27 : List (ℕ × ℤ) := [
  (8194, -84), (46210, 42), (47362, 42), (33410, -21), (33858, -21),
  (58114, 21), (59458, 21)
]

theorem row27_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (13,1) 0)) 7 (13,1)
      (phaseReal (residualPhase 7 (13,1))) = row27 := by
  have hs : sourceBucket 7 (13,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row27_eq

def row28 : List (ℕ × ℤ) := [
  (16388, 84), (54404, -42), (55556, -42), (57988, 21), (58436, 21),
  (33540, -21), (34884, -21)
]

theorem row28_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (14,0) 0)) 7 (14,0)
      (phaseReal (residualPhase 7 (14,0))) = row28 := by
  have hs : sourceBucket 7 (14,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row28_eq

def row29 : List (ℕ × ℤ) := [
  (16388, -84), (54404, 42), (55556, 42), (57988, -21), (58436, -21),
  (33540, -21), (34884, -21)
]

theorem row29_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (14,1) 0)) 7 (14,1)
      (phaseReal (residualPhase 7 (14,1))) = row29 := by
  have hs : sourceBucket 7 (14,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row29_eq

def row30 : List (ℕ × ℤ) := [
  (32776, 84), (5256, -42), (6408, -42), (8840, 21), (9288, 21),
  (17160, 21), (18504, 21)
]

theorem row30_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (15,0) 0)) 7 (15,0)
      (phaseReal (residualPhase 7 (15,0))) = row30 := by
  have hs : sourceBucket 7 (15,0) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row30_eq

def row31 : List (ℕ × ℤ) := [
  (32776, -84), (5256, -42), (6408, -42), (8840, 21), (9288, 21),
  (17160, 21), (18504, 21)
]

theorem row31_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (15,1) 0)) 7 (15,1)
      (phaseReal (residualPhase 7 (15,1))) = row31 := by
  have hs : sourceBucket 7 (15,1) 0 = 0 := by decide +kernel
  rw [hs, source0_eq]
  decide +kernel

#print axioms row31_eq

def row32 : List (ℕ × ℤ) := [
  (4752, 21), (5200, 21), (8784, -42), (10512, -42), (17680, 21),
  (18576, 21), (47952, -42), (48528, -42), (55120, 21), (56016, 21),
  (59280, 21), (60624, 21)
]

theorem row32_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (16,0) 0)) 7 (16,0)
      (phaseReal (residualPhase 7 (16,0))) = row32 := by
  have hs : sourceBucket 7 (16,0) 0 = 1 := by decide +kernel
  rw [hs, source1_eq]
  decide +kernel

#print axioms row32_eq

def row33 : List (ℕ × ℤ) := [
  (4752, 21), (5200, 21), (8784, -42), (10512, -42), (17680, 21),
  (18576, 21), (47952, -42), (48528, -42), (55120, 21), (56016, 21),
  (59280, 21), (60624, 21)
]

theorem row33_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (16,1) 0)) 7 (16,1)
      (phaseReal (residualPhase 7 (16,1))) = row33 := by
  have hs : sourceBucket 7 (16,1) 0 = 1 := by decide +kernel
  rw [hs, source1_eq]
  decide +kernel

#print axioms row33_eq

def row34 : List (ℕ × ℤ) := [
  (4896, 21), (6240, 21), (9504, 21), (10400, 21), (16992, -42),
  (17568, -42), (46944, 21), (47840, 21), (55008, -42), (56736, -42),
  (60320, 21), (60768, 21)
]

theorem row34_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (17,0) 0)) 7 (17,0)
      (phaseReal (residualPhase 7 (17,0))) = row34 := by
  have hs : sourceBucket 7 (17,0) 0 = 2 := by decide +kernel
  rw [hs, source2_eq]
  decide +kernel

#print axioms row34_eq

def row35 : List (ℕ × ℤ) := [
  (4896, 21), (6240, 21), (9504, 21), (10400, 21), (16992, -42),
  (17568, -42), (46944, 21), (47840, 21), (55008, -42), (56736, -42),
  (60320, 21), (60768, 21)
]

theorem row35_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (17,1) 0)) 7 (17,1)
      (phaseReal (residualPhase 7 (17,1))) = row35 := by
  have hs : sourceBucket 7 (17,1) 0 = 2 := by decide +kernel
  rw [hs, source2_eq]
  decide +kernel

#print axioms row35_eq

def row36 : List (ℕ × ℤ) := [
  (5200, -42), (6240, -42), (8784, 21), (9288, 21), (16992, 21),
  (18504, 21), (33858, 42), (34884, 42), (46600, 18), (46800, 6),
  (46944, -24), (47840, 15), (47952, 15), (48160, 39), (48456, 39),
  (55008, 15), (55120, 15), (55816, 18), (56016, -24), (56160, 6),
  (56336, -39), (56520, -39), (58912, -24), (59208, -24), (59920, 24),
  (60104, 24), (60424, 48), (60624, -24), (60768, -24)
]

theorem row36_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (18,0) 0)) 7 (18,0)
      (phaseReal (residualPhase 7 (18,0))) = row36 := by
  have hs : sourceBucket 7 (18,0) 0 = 4 := by decide +kernel
  rw [hs, source4_eq]
  decide +kernel

#print axioms row36_eq

def row37 : List (ℕ × ℤ) := [
  (5200, -42), (6240, -42), (8784, 21), (9288, 21), (16992, 21),
  (18504, 21), (33858, 42), (34884, 42), (46600, -18), (46800, 6),
  (46944, -24), (47840, 15), (47952, 15), (48160, -39), (48456, 39),
  (55008, 15), (55120, 15), (55816, -18), (56016, -24), (56160, 6),
  (56336, 39), (56520, -39), (58912, 24), (59208, -24), (59920, -24),
  (60104, 24), (60424, -48), (60624, -24), (60768, -24)
]

theorem row37_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (18,1) 0)) 7 (18,1)
      (phaseReal (residualPhase 7 (18,1))) = row37 := by
  have hs : sourceBucket 7 (18,1) 0 = 4 := by decide +kernel
  rw [hs, source4_eq]
  decide +kernel

#print axioms row37_eq

def row38 : List (ℕ × ℤ) := [
  (4752, 21), (5256, 21), (8840, -42), (10400, -42), (17568, 21),
  (18576, 21), (33410, -21), (33921, -21), (46800, -6), (46600, 6),
  (47840, 6), (48008, -48), (48160, 48), (48528, 6), (55008, 6),
  (55176, 15), (56016, -18), (55816, 39), (56520, -24), (56336, -39),
  (56736, 15), (58912, -15), (59280, 6), (60104, 39), (59920, 24),
  (60320, 15), (60624, -18), (60424, 39)
]

theorem row38_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (19,0) 0)) 7 (19,0)
      (phaseReal (residualPhase 7 (19,0))) = row38 := by
  have hs : sourceBucket 7 (19,0) 0 = 8 := by decide +kernel
  rw [hs, source8_eq]
  decide +kernel

#print axioms row38_eq

def row39 : List (ℕ × ℤ) := [
  (4752, 21), (5256, 21), (8840, -42), (10400, -42), (17568, 21),
  (18576, 21), (33410, -21), (33921, -21), (46800, -6), (46600, -6),
  (47840, 6), (48008, -48), (48160, -48), (48528, 6), (55008, 6),
  (55176, 15), (56016, -18), (55816, -39), (56520, -24), (56336, 39),
  (56736, 15), (58912, 15), (59280, 6), (60104, 39), (59920, -24),
  (60320, 15), (60624, -18), (60424, -39)
]

theorem row39_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (19,1) 0)) 7 (19,1)
      (phaseReal (residualPhase 7 (19,1))) = row39 := by
  have hs : sourceBucket 7 (19,1) 0 = 8 := by decide +kernel
  rw [hs, source8_eq]
  decide +kernel

#print axioms row39_eq

def row40 : List (ℕ × ℤ) := [
  (4896, 21), (6408, 21), (9504, 21), (10512, 21), (17160, -42),
  (17680, -42), (33540, -21), (35073, -21), (46944, -18), (46600, 39),
  (47952, 6), (48008, -15), (48456, 24), (48528, 15), (48160, 39),
  (55120, 6), (55176, 48), (56160, -6), (55816, 6), (56736, 6),
  (56336, -48), (59208, -39), (59280, 15), (58912, -24), (60320, 6),
  (59920, 15), (60768, -18), (60424, 39)
]

theorem row40_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (20,0) 0)) 7 (20,0)
      (phaseReal (residualPhase 7 (20,0))) = row40 := by
  have hs : sourceBucket 7 (20,0) 0 = 16 := by decide +kernel
  rw [hs, source16_eq]
  decide +kernel

#print axioms row40_eq

def row41 : List (ℕ × ℤ) := [
  (4896, 21), (6408, 21), (9504, 21), (10512, 21), (17160, -42),
  (17680, -42), (33540, -21), (35073, -21), (46944, -18), (46600, -39),
  (47952, 6), (48008, -15), (48456, 24), (48528, 15), (48160, -39),
  (55120, 6), (55176, 48), (56160, -6), (55816, -6), (56736, 6),
  (56336, 48), (59208, -39), (59280, 15), (58912, 24), (60320, 6),
  (59920, -15), (60768, -18), (60424, -39)
]

theorem row41_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (20,1) 0)) 7 (20,1)
      (phaseReal (residualPhase 7 (20,1))) = row41 := by
  have hs : sourceBucket 7 (20,1) 0 = 16 := by decide +kernel
  rw [hs, source16_eq]
  decide +kernel

#print axioms row41_eq

def row42 : List (ℕ × ℤ) := [
  (4752, -42), (4896, -42), (8784, 21), (8840, 21), (16992, 21),
  (17160, 21), (33410, 42), (33540, 42), (45256, 18), (45472, 39),
  (46800, 6), (46944, 15), (47840, -24), (47952, 15), (48008, 39),
  (53576, 18), (53648, -39), (55008, 15), (55120, -24), (55176, -39),
  (56016, 15), (56160, 6), (57568, -24), (57680, 24), (57736, 48),
  (59208, 24), (59280, -24), (60104, -24), (60320, -24)
]

theorem row42_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (21,0) 0)) 7 (21,0)
      (phaseReal (residualPhase 7 (21,0))) = row42 := by
  have hs : sourceBucket 7 (21,0) 0 = 32 := by decide +kernel
  rw [hs, source32_eq]
  decide +kernel

#print axioms row42_eq

def row43 : List (ℕ × ℤ) := [
  (4752, -42), (4896, -42), (8784, 21), (8840, 21), (16992, 21),
  (17160, 21), (33410, 42), (33540, 42), (45256, -18), (45472, -39),
  (46800, 6), (46944, 15), (47840, -24), (47952, 15), (48008, 39),
  (53576, -18), (53648, 39), (55008, 15), (55120, -24), (55176, -39),
  (56016, 15), (56160, 6), (57568, 24), (57680, -24), (57736, -48),
  (59208, 24), (59280, -24), (60104, -24), (60320, -24)
]

theorem row43_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (21,1) 0)) 7 (21,1)
      (phaseReal (residualPhase 7 (21,1))) = row43 := by
  have hs : sourceBucket 7 (21,1) 0 = 32 := by decide +kernel
  rw [hs, source32_eq]
  decide +kernel

#print axioms row43_eq

def row44 : List (ℕ × ℤ) := [
  (5200, 21), (5256, 21), (9288, -42), (9504, -42), (17568, 21),
  (17680, 21), (33858, -21), (33921, -21), (46800, -6), (46944, 6),
  (45256, 6), (45472, 48), (48456, -48), (48528, 6), (55008, 6),
  (55120, -18), (55176, -24), (53576, 39), (53648, -39), (56520, 15),
  (56736, 15), (59208, 39), (59280, -18), (57568, -15), (57680, 24),
  (57736, 39), (60624, 6), (60768, 15)
]

theorem row44_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (22,0) 0)) 7 (22,0)
      (phaseReal (residualPhase 7 (22,0))) = row44 := by
  have hs : sourceBucket 7 (22,0) 0 = 64 := by decide +kernel
  rw [hs, source64_eq]
  decide +kernel

#print axioms row44_eq

def row45 : List (ℕ × ℤ) := [
  (5200, 21), (5256, 21), (9288, -42), (9504, -42), (17568, 21),
  (17680, 21), (33858, -21), (33921, -21), (46800, -6), (46944, 6),
  (45256, -6), (45472, -48), (48456, -48), (48528, 6), (55008, 6),
  (55120, -18), (55176, -24), (53576, -39), (53648, 39), (56520, 15),
  (56736, 15), (59208, 39), (59280, -18), (57568, 15), (57680, -24),
  (57736, -39), (60624, 6), (60768, 15)
]

theorem row45_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (22,1) 0)) 7 (22,1)
      (phaseReal (residualPhase 7 (22,1))) = row45 := by
  have hs : sourceBucket 7 (22,1) 0 = 64 := by decide +kernel
  rw [hs, source64_eq]
  decide +kernel

#print axioms row45_eq

def row46 : List (ℕ × ℤ) := [
  (6240, 21), (6408, 21), (10400, 21), (10512, 21), (18504, -42),
  (18576, -42), (34884, -21), (35073, -21), (47840, -18), (47952, 6),
  (48008, 24), (48456, -15), (48528, 15), (45256, 39), (45472, 39),
  (56016, 6), (56160, -6), (56520, 48), (56736, 6), (53576, 6),
  (53648, -48), (60104, -39), (60320, -18), (60624, 15), (60768, 6),
  (57568, -24), (57680, 15), (57736, 39)
]

theorem row46_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (23,0) 0)) 7 (23,0)
      (phaseReal (residualPhase 7 (23,0))) = row46 := by
  have hs : sourceBucket 7 (23,0) 0 = 128 := by decide +kernel
  rw [hs, source128_eq]
  decide +kernel

#print axioms row46_eq

def row47 : List (ℕ × ℤ) := [
  (6240, 21), (6408, 21), (10400, 21), (10512, 21), (18504, -42),
  (18576, -42), (34884, -21), (35073, -21), (47840, -18), (47952, 6),
  (48008, 24), (48456, -15), (48528, 15), (45256, -39), (45472, -39),
  (56016, 6), (56160, -6), (56520, 48), (56736, 6), (53576, -6),
  (53648, 48), (60104, -39), (60320, -18), (60624, 15), (60768, 6),
  (57568, 24), (57680, -15), (57736, -39)
]

theorem row47_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (23,1) 0)) 7 (23,1)
      (phaseReal (residualPhase 7 (23,1))) = row47 := by
  have hs : sourceBucket 7 (23,1) 0 = 128 := by decide +kernel
  rw [hs, source128_eq]
  decide +kernel

#print axioms row47_eq

def rowTable : Fin 24 → Fin 2 → List (ℕ × ℤ)
  | 0, 0 => row00
  | 0, 1 => row01
  | 1, 0 => row02
  | 1, 1 => row03
  | 2, 0 => row04
  | 2, 1 => row05
  | 3, 0 => row06
  | 3, 1 => row07
  | 4, 0 => row08
  | 4, 1 => row09
  | 5, 0 => row10
  | 5, 1 => row11
  | 6, 0 => row12
  | 6, 1 => row13
  | 7, 0 => row14
  | 7, 1 => row15
  | 8, 0 => row16
  | 8, 1 => row17
  | 9, 0 => row18
  | 9, 1 => row19
  | 10, 0 => row20
  | 10, 1 => row21
  | 11, 0 => row22
  | 11, 1 => row23
  | 12, 0 => row24
  | 12, 1 => row25
  | 13, 0 => row26
  | 13, 1 => row27
  | 14, 0 => row28
  | 14, 1 => row29
  | 15, 0 => row30
  | 15, 1 => row31
  | 16, 0 => row32
  | 16, 1 => row33
  | 17, 0 => row34
  | 17, 1 => row35
  | 18, 0 => row36
  | 18, 1 => row37
  | 19, 0 => row38
  | 19, 1 => row39
  | 20, 0 => row40
  | 20, 1 => row41
  | 21, 0 => row42
  | 21, 1 => row43
  | 22, 0 => row44
  | 22, 1 => row45
  | 23, 0 => row46
  | 23, 1 => row47

theorem rowTable_source (j : Fin 24) (e : Fin 2) :
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (j,e) 0)) 7 (j,e)
      (phaseReal (residualPhase 7 (j,e))) = rowTable j e := by
  fin_cases j <;> fin_cases e
  · exact row00_eq
  · exact row01_eq
  · exact row02_eq
  · exact row03_eq
  · exact row04_eq
  · exact row05_eq
  · exact row06_eq
  · exact row07_eq
  · exact row08_eq
  · exact row09_eq
  · exact row10_eq
  · exact row11_eq
  · exact row12_eq
  · exact row13_eq
  · exact row14_eq
  · exact row15_eq
  · exact row16_eq
  · exact row17_eq
  · exact row18_eq
  · exact row19_eq
  · exact row20_eq
  · exact row21_eq
  · exact row22_eq
  · exact row23_eq
  · exact row24_eq
  · exact row25_eq
  · exact row26_eq
  · exact row27_eq
  · exact row28_eq
  · exact row29_eq
  · exact row30_eq
  · exact row31_eq
  · exact row32_eq
  · exact row33_eq
  · exact row34_eq
  · exact row35_eq
  · exact row36_eq
  · exact row37_eq
  · exact row38_eq
  · exact row39_eq
  · exact row40_eq
  · exact row41_eq
  · exact row42_eq
  · exact row43_eq
  · exact row44_eq
  · exact row45_eq
  · exact row46_eq
  · exact row47_eq

#print axioms rowTable_source

def literalRows : List (ℕ × ℤ) := [
  (4097, 84), (33921, 42), (35073, 42), (45697, -21), (46145, -21),
  (54017, -21), (55361, -21), (4097, -84), (33921, 42), (35073, 42),
  (45697, 21), (46145, 21), (54017, 21), (55361, 21), (8194, 84),
  (46210, -42), (47362, -42), (33410, -21), (33858, -21), (58114, -21),
  (59458, -21), (8194, -84), (46210, 42), (47362, 42), (33410, -21),
  (33858, -21), (58114, 21), (59458, 21), (16388, 84), (54404, -42),
  (55556, -42), (57988, 21), (58436, 21), (33540, -21), (34884, -21),
  (16388, -84), (54404, 42), (55556, 42), (57988, -21), (58436, -21),
  (33540, -21), (34884, -21), (32776, 84), (5256, -42), (6408, -42),
  (8840, 21), (9288, 21), (17160, 21), (18504, 21), (32776, -84),
  (5256, -42), (6408, -42), (8840, 21), (9288, 21), (17160, 21),
  (18504, 21), (4752, 21), (5200, 21), (8784, -42), (10512, -42),
  (17680, 21), (18576, 21), (47952, -42), (48528, -42), (55120, 21),
  (56016, 21), (59280, 21), (60624, 21), (4752, 21), (5200, 21),
  (8784, -42), (10512, -42), (17680, 21), (18576, 21), (47952, -42),
  (48528, -42), (55120, 21), (56016, 21), (59280, 21), (60624, 21),
  (4896, 21), (6240, 21), (9504, 21), (10400, 21), (16992, -42),
  (17568, -42), (46944, 21), (47840, 21), (55008, -42), (56736, -42),
  (60320, 21), (60768, 21), (4896, 21), (6240, 21), (9504, 21),
  (10400, 21), (16992, -42), (17568, -42), (46944, 21), (47840, 21),
  (55008, -42), (56736, -42), (60320, 21), (60768, 21), (5200, -42),
  (6240, -42), (8784, 21), (9288, 21), (16992, 21), (18504, 21),
  (33858, 42), (34884, 42), (46600, 18), (46800, 6), (46944, -24),
  (47840, 15), (47952, 15), (48160, 39), (48456, 39), (55008, 15),
  (55120, 15), (55816, 18), (56016, -24), (56160, 6), (56336, -39),
  (56520, -39), (58912, -24), (59208, -24), (59920, 24), (60104, 24),
  (60424, 48), (60624, -24), (60768, -24), (5200, -42), (6240, -42),
  (8784, 21), (9288, 21), (16992, 21), (18504, 21), (33858, 42),
  (34884, 42), (46600, -18), (46800, 6), (46944, -24), (47840, 15),
  (47952, 15), (48160, -39), (48456, 39), (55008, 15), (55120, 15),
  (55816, -18), (56016, -24), (56160, 6), (56336, 39), (56520, -39),
  (58912, 24), (59208, -24), (59920, -24), (60104, 24), (60424, -48),
  (60624, -24), (60768, -24), (4752, 21), (5256, 21), (8840, -42),
  (10400, -42), (17568, 21), (18576, 21), (33410, -21), (33921, -21),
  (46800, -6), (46600, 6), (47840, 6), (48008, -48), (48160, 48),
  (48528, 6), (55008, 6), (55176, 15), (56016, -18), (55816, 39),
  (56520, -24), (56336, -39), (56736, 15), (58912, -15), (59280, 6),
  (60104, 39), (59920, 24), (60320, 15), (60624, -18), (60424, 39),
  (4752, 21), (5256, 21), (8840, -42), (10400, -42), (17568, 21),
  (18576, 21), (33410, -21), (33921, -21), (46800, -6), (46600, -6),
  (47840, 6), (48008, -48), (48160, -48), (48528, 6), (55008, 6),
  (55176, 15), (56016, -18), (55816, -39), (56520, -24), (56336, 39),
  (56736, 15), (58912, 15), (59280, 6), (60104, 39), (59920, -24),
  (60320, 15), (60624, -18), (60424, -39), (4896, 21), (6408, 21),
  (9504, 21), (10512, 21), (17160, -42), (17680, -42), (33540, -21),
  (35073, -21), (46944, -18), (46600, 39), (47952, 6), (48008, -15),
  (48456, 24), (48528, 15), (48160, 39), (55120, 6), (55176, 48),
  (56160, -6), (55816, 6), (56736, 6), (56336, -48), (59208, -39),
  (59280, 15), (58912, -24), (60320, 6), (59920, 15), (60768, -18),
  (60424, 39), (4896, 21), (6408, 21), (9504, 21), (10512, 21),
  (17160, -42), (17680, -42), (33540, -21), (35073, -21), (46944, -18),
  (46600, -39), (47952, 6), (48008, -15), (48456, 24), (48528, 15),
  (48160, -39), (55120, 6), (55176, 48), (56160, -6), (55816, -6),
  (56736, 6), (56336, 48), (59208, -39), (59280, 15), (58912, 24),
  (60320, 6), (59920, -15), (60768, -18), (60424, -39), (4752, -42),
  (4896, -42), (8784, 21), (8840, 21), (16992, 21), (17160, 21),
  (33410, 42), (33540, 42), (45256, 18), (45472, 39), (46800, 6),
  (46944, 15), (47840, -24), (47952, 15), (48008, 39), (53576, 18),
  (53648, -39), (55008, 15), (55120, -24), (55176, -39), (56016, 15),
  (56160, 6), (57568, -24), (57680, 24), (57736, 48), (59208, 24),
  (59280, -24), (60104, -24), (60320, -24), (4752, -42), (4896, -42),
  (8784, 21), (8840, 21), (16992, 21), (17160, 21), (33410, 42),
  (33540, 42), (45256, -18), (45472, -39), (46800, 6), (46944, 15),
  (47840, -24), (47952, 15), (48008, 39), (53576, -18), (53648, 39),
  (55008, 15), (55120, -24), (55176, -39), (56016, 15), (56160, 6),
  (57568, 24), (57680, -24), (57736, -48), (59208, 24), (59280, -24),
  (60104, -24), (60320, -24), (5200, 21), (5256, 21), (9288, -42),
  (9504, -42), (17568, 21), (17680, 21), (33858, -21), (33921, -21),
  (46800, -6), (46944, 6), (45256, 6), (45472, 48), (48456, -48),
  (48528, 6), (55008, 6), (55120, -18), (55176, -24), (53576, 39),
  (53648, -39), (56520, 15), (56736, 15), (59208, 39), (59280, -18),
  (57568, -15), (57680, 24), (57736, 39), (60624, 6), (60768, 15),
  (5200, 21), (5256, 21), (9288, -42), (9504, -42), (17568, 21),
  (17680, 21), (33858, -21), (33921, -21), (46800, -6), (46944, 6),
  (45256, -6), (45472, -48), (48456, -48), (48528, 6), (55008, 6),
  (55120, -18), (55176, -24), (53576, -39), (53648, 39), (56520, 15),
  (56736, 15), (59208, 39), (59280, -18), (57568, 15), (57680, -24),
  (57736, -39), (60624, 6), (60768, 15), (6240, 21), (6408, 21),
  (10400, 21), (10512, 21), (18504, -42), (18576, -42), (34884, -21),
  (35073, -21), (47840, -18), (47952, 6), (48008, 24), (48456, -15),
  (48528, 15), (45256, 39), (45472, 39), (56016, 6), (56160, -6),
  (56520, 48), (56736, 6), (53576, 6), (53648, -48), (60104, -39),
  (60320, -18), (60624, 15), (60768, 6), (57568, -24), (57680, 15),
  (57736, 39), (6240, 21), (6408, 21), (10400, 21), (10512, 21),
  (18504, -42), (18576, -42), (34884, -21), (35073, -21), (47840, -18),
  (47952, 6), (48008, 24), (48456, -15), (48528, 15), (45256, -39),
  (45472, -39), (56016, 6), (56160, -6), (56520, 48), (56736, 6),
  (53576, -6), (53648, 48), (60104, -39), (60320, -18), (60624, 15),
  (60768, 6), (57568, 24), (57680, -15), (57736, -39), (4097, 84),
  (33921, 42), (35073, 42), (45697, -21), (46145, -21), (54017, -21),
  (55361, -21), (4097, -84), (33921, 42), (35073, 42), (45697, 21),
  (46145, 21), (54017, 21), (55361, 21), (8194, 84), (46210, -42),
  (47362, -42), (33410, -21), (33858, -21), (58114, -21), (59458, -21),
  (8194, -84), (46210, 42), (47362, 42), (33410, -21), (33858, -21),
  (58114, 21), (59458, 21), (16388, 84), (54404, -42), (55556, -42),
  (57988, 21), (58436, 21), (33540, -21), (34884, -21), (16388, -84),
  (54404, 42), (55556, 42), (57988, -21), (58436, -21), (33540, -21),
  (34884, -21), (32776, 84), (5256, -42), (6408, -42), (8840, 21),
  (9288, 21), (17160, 21), (18504, 21), (32776, -84), (5256, -42),
  (6408, -42), (8840, 21), (9288, 21), (17160, 21), (18504, 21),
  (4752, 21), (5200, 21), (8784, -42), (10512, -42), (17680, 21),
  (18576, 21), (47952, -42), (48528, -42), (55120, 21), (56016, 21),
  (59280, 21), (60624, 21), (4752, 21), (5200, 21), (8784, -42),
  (10512, -42), (17680, 21), (18576, 21), (47952, -42), (48528, -42),
  (55120, 21), (56016, 21), (59280, 21), (60624, 21), (4896, 21),
  (6240, 21), (9504, 21), (10400, 21), (16992, -42), (17568, -42),
  (46944, 21), (47840, 21), (55008, -42), (56736, -42), (60320, 21),
  (60768, 21), (4896, 21), (6240, 21), (9504, 21), (10400, 21),
  (16992, -42), (17568, -42), (46944, 21), (47840, 21), (55008, -42),
  (56736, -42), (60320, 21), (60768, 21), (5200, -42), (6240, -42),
  (8784, 21), (9288, 21), (16992, 21), (18504, 21), (33858, 42),
  (34884, 42), (46600, 18), (46800, 6), (46944, -24), (47840, 15),
  (47952, 15), (48160, 39), (48456, 39), (55008, 15), (55120, 15),
  (55816, 18), (56016, -24), (56160, 6), (56336, -39), (56520, -39),
  (58912, -24), (59208, -24), (59920, 24), (60104, 24), (60424, 48),
  (60624, -24), (60768, -24), (5200, -42), (6240, -42), (8784, 21),
  (9288, 21), (16992, 21), (18504, 21), (33858, 42), (34884, 42),
  (46600, -18), (46800, 6), (46944, -24), (47840, 15), (47952, 15),
  (48160, -39), (48456, 39), (55008, 15), (55120, 15), (55816, -18),
  (56016, -24), (56160, 6), (56336, 39), (56520, -39), (58912, 24),
  (59208, -24), (59920, -24), (60104, 24), (60424, -48), (60624, -24),
  (60768, -24), (4752, 21), (5256, 21), (8840, -42), (10400, -42),
  (17568, 21), (18576, 21), (33410, -21), (33921, -21), (46800, -6),
  (46600, 6), (47840, 6), (48008, -48), (48160, 48), (48528, 6),
  (55008, 6), (55176, 15), (56016, -18), (55816, 39), (56520, -24),
  (56336, -39), (56736, 15), (58912, -15), (59280, 6), (60104, 39),
  (59920, 24), (60320, 15), (60624, -18), (60424, 39), (4752, 21),
  (5256, 21), (8840, -42), (10400, -42), (17568, 21), (18576, 21),
  (33410, -21), (33921, -21), (46800, -6), (46600, -6), (47840, 6),
  (48008, -48), (48160, -48), (48528, 6), (55008, 6), (55176, 15),
  (56016, -18), (55816, -39), (56520, -24), (56336, 39), (56736, 15),
  (58912, 15), (59280, 6), (60104, 39), (59920, -24), (60320, 15),
  (60624, -18), (60424, -39), (4896, 21), (6408, 21), (9504, 21),
  (10512, 21), (17160, -42), (17680, -42), (33540, -21), (35073, -21),
  (46944, -18), (46600, 39), (47952, 6), (48008, -15), (48456, 24),
  (48528, 15), (48160, 39), (55120, 6), (55176, 48), (56160, -6),
  (55816, 6), (56736, 6), (56336, -48), (59208, -39), (59280, 15),
  (58912, -24), (60320, 6), (59920, 15), (60768, -18), (60424, 39),
  (4896, 21), (6408, 21), (9504, 21), (10512, 21), (17160, -42),
  (17680, -42), (33540, -21), (35073, -21), (46944, -18), (46600, -39),
  (47952, 6), (48008, -15), (48456, 24), (48528, 15), (48160, -39),
  (55120, 6), (55176, 48), (56160, -6), (55816, -6), (56736, 6),
  (56336, 48), (59208, -39), (59280, 15), (58912, 24), (60320, 6),
  (59920, -15), (60768, -18), (60424, -39), (4752, -42), (4896, -42),
  (8784, 21), (8840, 21), (16992, 21), (17160, 21), (33410, 42),
  (33540, 42), (45256, 18), (45472, 39), (46800, 6), (46944, 15),
  (47840, -24), (47952, 15), (48008, 39), (53576, 18), (53648, -39),
  (55008, 15), (55120, -24), (55176, -39), (56016, 15), (56160, 6),
  (57568, -24), (57680, 24), (57736, 48), (59208, 24), (59280, -24),
  (60104, -24), (60320, -24), (4752, -42), (4896, -42), (8784, 21),
  (8840, 21), (16992, 21), (17160, 21), (33410, 42), (33540, 42),
  (45256, -18), (45472, -39), (46800, 6), (46944, 15), (47840, -24),
  (47952, 15), (48008, 39), (53576, -18), (53648, 39), (55008, 15),
  (55120, -24), (55176, -39), (56016, 15), (56160, 6), (57568, 24),
  (57680, -24), (57736, -48), (59208, 24), (59280, -24), (60104, -24),
  (60320, -24), (5200, 21), (5256, 21), (9288, -42), (9504, -42),
  (17568, 21), (17680, 21), (33858, -21), (33921, -21), (46800, -6),
  (46944, 6), (45256, 6), (45472, 48), (48456, -48), (48528, 6),
  (55008, 6), (55120, -18), (55176, -24), (53576, 39), (53648, -39),
  (56520, 15), (56736, 15), (59208, 39), (59280, -18), (57568, -15),
  (57680, 24), (57736, 39), (60624, 6), (60768, 15), (5200, 21),
  (5256, 21), (9288, -42), (9504, -42), (17568, 21), (17680, 21),
  (33858, -21), (33921, -21), (46800, -6), (46944, 6), (45256, -6),
  (45472, -48), (48456, -48), (48528, 6), (55008, 6), (55120, -18),
  (55176, -24), (53576, -39), (53648, 39), (56520, 15), (56736, 15),
  (59208, 39), (59280, -18), (57568, 15), (57680, -24), (57736, -39),
  (60624, 6), (60768, 15), (6240, 21), (6408, 21), (10400, 21),
  (10512, 21), (18504, -42), (18576, -42), (34884, -21), (35073, -21),
  (47840, -18), (47952, 6), (48008, 24), (48456, -15), (48528, 15),
  (45256, 39), (45472, 39), (56016, 6), (56160, -6), (56520, 48),
  (56736, 6), (53576, 6), (53648, -48), (60104, -39), (60320, -18),
  (60624, 15), (60768, 6), (57568, -24), (57680, 15), (57736, 39),
  (6240, 21), (6408, 21), (10400, 21), (10512, 21), (18504, -42),
  (18576, -42), (34884, -21), (35073, -21), (47840, -18), (47952, 6),
  (48008, 24), (48456, -15), (48528, 15), (45256, -39), (45472, -39),
  (56016, 6), (56160, -6), (56520, 48), (56736, 6), (53576, -6),
  (53648, 48), (60104, -39), (60320, -18), (60624, 15), (60768, 6),
  (57568, 24), (57680, -15), (57736, -39)
]

theorem rowTable_literal :
    ((List.finRange 24).flatMap fun j =>
      (List.finRange 2).flatMap fun e => rowTable j e) = literalRows := by
  decide +kernel

#print axioms rowTable_literal

theorem bucket0Real7_source : bucketPhaseRecords 0 7 phaseReal = literalRows := by
  calc
    _ = ((List.finRange 24).flatMap fun j =>
        (List.finRange 2).flatMap fun e => rowTable j e) := by
      unfold bucketPhaseRecords
      simp only [rowTable_source]
    _ = _ := rowTable_literal

#print axioms bucket0Real7_source

end FCP.BFSSFixed52.Bucket0Real7
