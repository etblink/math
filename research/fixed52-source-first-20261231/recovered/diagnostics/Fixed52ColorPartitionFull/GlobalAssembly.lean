import diagnostics.Fixed52ColorPartitionFull.G000.Assembly
import diagnostics.Fixed52ColorPartitionFull.G002.Assembly
import diagnostics.Fixed52ColorPartitionFull.G004.Assembly
import diagnostics.Fixed52ColorPartitionFull.G006.Assembly
import diagnostics.Fixed52ColorPartitionFull.G012.Assembly
import diagnostics.Fixed52ColorPartitionFull.G014.Assembly
import diagnostics.Fixed52ColorPartitionFull.G016.Assembly
import diagnostics.Fixed52ColorPartitionFull.G018.Assembly
import diagnostics.Fixed52ColorPartitionFull.G020.Assembly
import diagnostics.Fixed52ColorPartitionFull.G022.Assembly
import diagnostics.Fixed52ColorPartitionFull.G028.Assembly
import diagnostics.Fixed52ColorPartitionFull.G030.Assembly
import diagnostics.Fixed52ColorPartitionFull.G032.Assembly
import diagnostics.Fixed52ColorPartitionFull.G034.Assembly
import diagnostics.Fixed52ColorPartitionFull.G036.Assembly
import diagnostics.Fixed52ColorPartitionFull.G038.Assembly
import diagnostics.Fixed52ColorPartitionFull.G044.Assembly
import diagnostics.Fixed52ColorPartitionFull.G046.Assembly
import diagnostics.Fixed52ColorPartitionFull.G048.Assembly
import diagnostics.Fixed52ColorPartitionFull.G050.Assembly
import diagnostics.Fixed52ColorPartitionFull.G052.Assembly
import diagnostics.Fixed52ColorPartitionFull.G054.Assembly
import diagnostics.Fixed52ColorPartitionFull.G060.Assembly
import diagnostics.Fixed52ColorPartitionFull.G062.Assembly
import diagnostics.Fixed52ColorPartitionFull.G096.Assembly
import diagnostics.Fixed52ColorPartitionFull.G098.Assembly
import diagnostics.Fixed52ColorPartitionFull.G100.Assembly
import diagnostics.Fixed52ColorPartitionFull.G102.Assembly
import diagnostics.Fixed52ColorPartitionFull.G108.Assembly
import diagnostics.Fixed52ColorPartitionFull.G110.Assembly
import diagnostics.Fixed52ColorPartitionFull.G112.Assembly
import diagnostics.Fixed52ColorPartitionFull.G114.Assembly
import diagnostics.Fixed52ColorPartitionFull.G116.Assembly
import diagnostics.Fixed52ColorPartitionFull.G118.Assembly
import diagnostics.Fixed52ColorPartitionFull.G124.Assembly
import diagnostics.Fixed52ColorPartitionFull.G126.Assembly
import diagnostics.Fixed52ColorPartitionFull.G128.Assembly
import diagnostics.Fixed52ColorPartitionFull.G130.Assembly
import diagnostics.Fixed52ColorPartitionFull.G132.Assembly
import diagnostics.Fixed52ColorPartitionFull.G134.Assembly
import diagnostics.Fixed52ColorPartitionFull.G140.Assembly
import diagnostics.Fixed52ColorPartitionFull.G142.Assembly
import diagnostics.Fixed52ColorPartitionFull.G144.Assembly
import diagnostics.Fixed52ColorPartitionFull.G146.Assembly
import diagnostics.Fixed52ColorPartitionFull.G148.Assembly
import diagnostics.Fixed52ColorPartitionFull.G150.Assembly
import diagnostics.Fixed52ColorPartitionFull.G156.Assembly
import diagnostics.Fixed52ColorPartitionFull.G158.Assembly
import diagnostics.Fixed52ColorPartitionFull.G160.Assembly
import diagnostics.Fixed52ColorPartitionFull.G162.Assembly
import diagnostics.Fixed52ColorPartitionFull.G164.Assembly
import diagnostics.Fixed52ColorPartitionFull.G166.Assembly
import diagnostics.Fixed52ColorPartitionFull.G172.Assembly
import diagnostics.Fixed52ColorPartitionFull.G174.Assembly
import diagnostics.Fixed52ColorPartitionFull.G176.Assembly
import diagnostics.Fixed52ColorPartitionFull.G178.Assembly
import diagnostics.Fixed52ColorPartitionFull.G180.Assembly
import diagnostics.Fixed52ColorPartitionFull.G182.Assembly
import diagnostics.Fixed52ColorPartitionFull.G188.Assembly
import diagnostics.Fixed52ColorPartitionFull.G190.Assembly
import diagnostics.Fixed52ColorPartitionFull.G224.Assembly
import diagnostics.Fixed52ColorPartitionFull.G226.Assembly
import diagnostics.Fixed52ColorPartitionFull.G228.Assembly
import diagnostics.Fixed52ColorPartitionFull.G230.Assembly
import diagnostics.Fixed52ColorPartitionFull.G236.Assembly
import diagnostics.Fixed52ColorPartitionFull.G238.Assembly
import diagnostics.Fixed52ColorPartitionFull.G240.Assembly
import diagnostics.Fixed52ColorPartitionFull.G242.Assembly
import diagnostics.Fixed52ColorPartitionFull.G244.Assembly
import diagnostics.Fixed52ColorPartitionFull.G246.Assembly
import diagnostics.Fixed52ColorPartitionFull.G252.Assembly
import diagnostics.Fixed52ColorPartitionFull.G254.Assembly

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ColorPartitionFull.GlobalAssembly
open FCP.BFSSFixed52 FCP.BFSSMSYPackedColor OAI.BFSSQuantum

def allGroups : List Plane01SourceGroup := [
  FCP.BFSSFixed52ColorPartitionFull.G000.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G002.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G004.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G006.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G012.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G014.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G016.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G018.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G020.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G022.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G028.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G030.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G032.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G034.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G036.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G038.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G044.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G046.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G048.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G050.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G052.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G054.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G060.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G062.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G096.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G098.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G100.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G102.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G108.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G110.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G112.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G114.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G116.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G118.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G124.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G126.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G128.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G130.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G132.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G134.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G140.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G142.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G144.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G146.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G148.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G150.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G156.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G158.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G160.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G162.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G164.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G166.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G172.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G174.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G176.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G178.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G180.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G182.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G188.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G190.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G224.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G226.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G228.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G230.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G236.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G238.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G240.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G242.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G244.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G246.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G252.qualifiedGroup,
  FCP.BFSSFixed52ColorPartitionFull.G254.qualifiedGroup
]

private theorem checked_cons (b : Fin 256) {bs : List (Fin 256)}
    (h : blockCheck b.val = true)
    (ht : ∀ c ∈ bs, blockCheck c.val = true) :
    ∀ c ∈ b :: bs, blockCheck c.val = true := by
  intro c hc
  rcases List.mem_cons.mp hc with he | he
  · subst c
    exact h
  · exact ht c he

private theorem checked_nil : ∀ c ∈ ([] : List (Fin 256)), blockCheck c.val = true := by
  simp

private theorem checked_append {bs cs : List (Fin 256)}
    (hbs : ∀ b ∈ bs, blockCheck b.val = true)
    (hcs : ∀ b ∈ cs, blockCheck b.val = true) :
    ∀ b ∈ bs ++ cs, blockCheck b.val = true := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hbs b h
  · exact hcs b h

private theorem checked0 : ∀ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 0 FCP.BFSSFixed52ColorPartitionFull.G000.block000_checked (checked_cons 1 FCP.BFSSFixed52ColorPartitionFull.G000.block001_checked (checked_cons 2 FCP.BFSSFixed52ColorPartitionFull.G002.block002_checked (checked_cons 3 FCP.BFSSFixed52ColorPartitionFull.G002.block003_checked (checked_cons 4 FCP.BFSSFixed52ColorPartitionFull.G004.block004_checked (checked_cons 5 FCP.BFSSFixed52ColorPartitionFull.G004.block005_checked (checked_cons 6 FCP.BFSSFixed52ColorPartitionFull.G006.block006_checked (checked_cons 7 FCP.BFSSFixed52ColorPartitionFull.G006.block007_checked (checked_cons 8 FCP.BFSSFixed52ColorPartitionFull.G004.block008_checked (checked_cons 9 FCP.BFSSFixed52ColorPartitionFull.G004.block009_checked (checked_cons 10 FCP.BFSSFixed52ColorPartitionFull.G006.block010_checked (checked_cons 11 FCP.BFSSFixed52ColorPartitionFull.G006.block011_checked (checked_cons 12 FCP.BFSSFixed52ColorPartitionFull.G012.block012_checked (checked_cons 13 FCP.BFSSFixed52ColorPartitionFull.G012.block013_checked (checked_cons 14 FCP.BFSSFixed52ColorPartitionFull.G014.block014_checked (checked_cons 15 FCP.BFSSFixed52ColorPartitionFull.G014.block015_checked (checked_cons 16 FCP.BFSSFixed52ColorPartitionFull.G016.block016_checked (checked_cons 17 FCP.BFSSFixed52ColorPartitionFull.G016.block017_checked (checked_cons 18 FCP.BFSSFixed52ColorPartitionFull.G018.block018_checked (checked_cons 19 FCP.BFSSFixed52ColorPartitionFull.G018.block019_checked (checked_cons 20 FCP.BFSSFixed52ColorPartitionFull.G020.block020_checked (checked_cons 21 FCP.BFSSFixed52ColorPartitionFull.G020.block021_checked (checked_cons 22 FCP.BFSSFixed52ColorPartitionFull.G022.block022_checked (checked_cons 23 FCP.BFSSFixed52ColorPartitionFull.G022.block023_checked (checked_cons 24 FCP.BFSSFixed52ColorPartitionFull.G020.block024_checked (checked_cons 25 FCP.BFSSFixed52ColorPartitionFull.G020.block025_checked (checked_cons 26 FCP.BFSSFixed52ColorPartitionFull.G022.block026_checked (checked_cons 27 FCP.BFSSFixed52ColorPartitionFull.G022.block027_checked (checked_cons 28 FCP.BFSSFixed52ColorPartitionFull.G028.block028_checked (checked_cons 29 FCP.BFSSFixed52ColorPartitionFull.G028.block029_checked (checked_cons 30 FCP.BFSSFixed52ColorPartitionFull.G030.block030_checked (checked_cons 31 FCP.BFSSFixed52ColorPartitionFull.G030.block031_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked1 : ∀ b ∈ ([32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 32 FCP.BFSSFixed52ColorPartitionFull.G032.block032_checked (checked_cons 33 FCP.BFSSFixed52ColorPartitionFull.G032.block033_checked (checked_cons 34 FCP.BFSSFixed52ColorPartitionFull.G034.block034_checked (checked_cons 35 FCP.BFSSFixed52ColorPartitionFull.G034.block035_checked (checked_cons 36 FCP.BFSSFixed52ColorPartitionFull.G036.block036_checked (checked_cons 37 FCP.BFSSFixed52ColorPartitionFull.G036.block037_checked (checked_cons 38 FCP.BFSSFixed52ColorPartitionFull.G038.block038_checked (checked_cons 39 FCP.BFSSFixed52ColorPartitionFull.G038.block039_checked (checked_cons 40 FCP.BFSSFixed52ColorPartitionFull.G036.block040_checked (checked_cons 41 FCP.BFSSFixed52ColorPartitionFull.G036.block041_checked (checked_cons 42 FCP.BFSSFixed52ColorPartitionFull.G038.block042_checked (checked_cons 43 FCP.BFSSFixed52ColorPartitionFull.G038.block043_checked (checked_cons 44 FCP.BFSSFixed52ColorPartitionFull.G044.block044_checked (checked_cons 45 FCP.BFSSFixed52ColorPartitionFull.G044.block045_checked (checked_cons 46 FCP.BFSSFixed52ColorPartitionFull.G046.block046_checked (checked_cons 47 FCP.BFSSFixed52ColorPartitionFull.G046.block047_checked (checked_cons 48 FCP.BFSSFixed52ColorPartitionFull.G048.block048_checked (checked_cons 49 FCP.BFSSFixed52ColorPartitionFull.G048.block049_checked (checked_cons 50 FCP.BFSSFixed52ColorPartitionFull.G050.block050_checked (checked_cons 51 FCP.BFSSFixed52ColorPartitionFull.G050.block051_checked (checked_cons 52 FCP.BFSSFixed52ColorPartitionFull.G052.block052_checked (checked_cons 53 FCP.BFSSFixed52ColorPartitionFull.G052.block053_checked (checked_cons 54 FCP.BFSSFixed52ColorPartitionFull.G054.block054_checked (checked_cons 55 FCP.BFSSFixed52ColorPartitionFull.G054.block055_checked (checked_cons 56 FCP.BFSSFixed52ColorPartitionFull.G052.block056_checked (checked_cons 57 FCP.BFSSFixed52ColorPartitionFull.G052.block057_checked (checked_cons 58 FCP.BFSSFixed52ColorPartitionFull.G054.block058_checked (checked_cons 59 FCP.BFSSFixed52ColorPartitionFull.G054.block059_checked (checked_cons 60 FCP.BFSSFixed52ColorPartitionFull.G060.block060_checked (checked_cons 61 FCP.BFSSFixed52ColorPartitionFull.G060.block061_checked (checked_cons 62 FCP.BFSSFixed52ColorPartitionFull.G062.block062_checked (checked_cons 63 FCP.BFSSFixed52ColorPartitionFull.G062.block063_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked2 : ∀ b ∈ ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 64 FCP.BFSSFixed52ColorPartitionFull.G032.block064_checked (checked_cons 65 FCP.BFSSFixed52ColorPartitionFull.G032.block065_checked (checked_cons 66 FCP.BFSSFixed52ColorPartitionFull.G034.block066_checked (checked_cons 67 FCP.BFSSFixed52ColorPartitionFull.G034.block067_checked (checked_cons 68 FCP.BFSSFixed52ColorPartitionFull.G036.block068_checked (checked_cons 69 FCP.BFSSFixed52ColorPartitionFull.G036.block069_checked (checked_cons 70 FCP.BFSSFixed52ColorPartitionFull.G038.block070_checked (checked_cons 71 FCP.BFSSFixed52ColorPartitionFull.G038.block071_checked (checked_cons 72 FCP.BFSSFixed52ColorPartitionFull.G036.block072_checked (checked_cons 73 FCP.BFSSFixed52ColorPartitionFull.G036.block073_checked (checked_cons 74 FCP.BFSSFixed52ColorPartitionFull.G038.block074_checked (checked_cons 75 FCP.BFSSFixed52ColorPartitionFull.G038.block075_checked (checked_cons 76 FCP.BFSSFixed52ColorPartitionFull.G044.block076_checked (checked_cons 77 FCP.BFSSFixed52ColorPartitionFull.G044.block077_checked (checked_cons 78 FCP.BFSSFixed52ColorPartitionFull.G046.block078_checked (checked_cons 79 FCP.BFSSFixed52ColorPartitionFull.G046.block079_checked (checked_cons 80 FCP.BFSSFixed52ColorPartitionFull.G048.block080_checked (checked_cons 81 FCP.BFSSFixed52ColorPartitionFull.G048.block081_checked (checked_cons 82 FCP.BFSSFixed52ColorPartitionFull.G050.block082_checked (checked_cons 83 FCP.BFSSFixed52ColorPartitionFull.G050.block083_checked (checked_cons 84 FCP.BFSSFixed52ColorPartitionFull.G052.block084_checked (checked_cons 85 FCP.BFSSFixed52ColorPartitionFull.G052.block085_checked (checked_cons 86 FCP.BFSSFixed52ColorPartitionFull.G054.block086_checked (checked_cons 87 FCP.BFSSFixed52ColorPartitionFull.G054.block087_checked (checked_cons 88 FCP.BFSSFixed52ColorPartitionFull.G052.block088_checked (checked_cons 89 FCP.BFSSFixed52ColorPartitionFull.G052.block089_checked (checked_cons 90 FCP.BFSSFixed52ColorPartitionFull.G054.block090_checked (checked_cons 91 FCP.BFSSFixed52ColorPartitionFull.G054.block091_checked (checked_cons 92 FCP.BFSSFixed52ColorPartitionFull.G060.block092_checked (checked_cons 93 FCP.BFSSFixed52ColorPartitionFull.G060.block093_checked (checked_cons 94 FCP.BFSSFixed52ColorPartitionFull.G062.block094_checked (checked_cons 95 FCP.BFSSFixed52ColorPartitionFull.G062.block095_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked3 : ∀ b ∈ ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 96 FCP.BFSSFixed52ColorPartitionFull.G096.block096_checked (checked_cons 97 FCP.BFSSFixed52ColorPartitionFull.G096.block097_checked (checked_cons 98 FCP.BFSSFixed52ColorPartitionFull.G098.block098_checked (checked_cons 99 FCP.BFSSFixed52ColorPartitionFull.G098.block099_checked (checked_cons 100 FCP.BFSSFixed52ColorPartitionFull.G100.block100_checked (checked_cons 101 FCP.BFSSFixed52ColorPartitionFull.G100.block101_checked (checked_cons 102 FCP.BFSSFixed52ColorPartitionFull.G102.block102_checked (checked_cons 103 FCP.BFSSFixed52ColorPartitionFull.G102.block103_checked (checked_cons 104 FCP.BFSSFixed52ColorPartitionFull.G100.block104_checked (checked_cons 105 FCP.BFSSFixed52ColorPartitionFull.G100.block105_checked (checked_cons 106 FCP.BFSSFixed52ColorPartitionFull.G102.block106_checked (checked_cons 107 FCP.BFSSFixed52ColorPartitionFull.G102.block107_checked (checked_cons 108 FCP.BFSSFixed52ColorPartitionFull.G108.block108_checked (checked_cons 109 FCP.BFSSFixed52ColorPartitionFull.G108.block109_checked (checked_cons 110 FCP.BFSSFixed52ColorPartitionFull.G110.block110_checked (checked_cons 111 FCP.BFSSFixed52ColorPartitionFull.G110.block111_checked (checked_cons 112 FCP.BFSSFixed52ColorPartitionFull.G112.block112_checked (checked_cons 113 FCP.BFSSFixed52ColorPartitionFull.G112.block113_checked (checked_cons 114 FCP.BFSSFixed52ColorPartitionFull.G114.block114_checked (checked_cons 115 FCP.BFSSFixed52ColorPartitionFull.G114.block115_checked (checked_cons 116 FCP.BFSSFixed52ColorPartitionFull.G116.block116_checked (checked_cons 117 FCP.BFSSFixed52ColorPartitionFull.G116.block117_checked (checked_cons 118 FCP.BFSSFixed52ColorPartitionFull.G118.block118_checked (checked_cons 119 FCP.BFSSFixed52ColorPartitionFull.G118.block119_checked (checked_cons 120 FCP.BFSSFixed52ColorPartitionFull.G116.block120_checked (checked_cons 121 FCP.BFSSFixed52ColorPartitionFull.G116.block121_checked (checked_cons 122 FCP.BFSSFixed52ColorPartitionFull.G118.block122_checked (checked_cons 123 FCP.BFSSFixed52ColorPartitionFull.G118.block123_checked (checked_cons 124 FCP.BFSSFixed52ColorPartitionFull.G124.block124_checked (checked_cons 125 FCP.BFSSFixed52ColorPartitionFull.G124.block125_checked (checked_cons 126 FCP.BFSSFixed52ColorPartitionFull.G126.block126_checked (checked_cons 127 FCP.BFSSFixed52ColorPartitionFull.G126.block127_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked4 : ∀ b ∈ ([128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 128 FCP.BFSSFixed52ColorPartitionFull.G128.block128_checked (checked_cons 129 FCP.BFSSFixed52ColorPartitionFull.G128.block129_checked (checked_cons 130 FCP.BFSSFixed52ColorPartitionFull.G130.block130_checked (checked_cons 131 FCP.BFSSFixed52ColorPartitionFull.G130.block131_checked (checked_cons 132 FCP.BFSSFixed52ColorPartitionFull.G132.block132_checked (checked_cons 133 FCP.BFSSFixed52ColorPartitionFull.G132.block133_checked (checked_cons 134 FCP.BFSSFixed52ColorPartitionFull.G134.block134_checked (checked_cons 135 FCP.BFSSFixed52ColorPartitionFull.G134.block135_checked (checked_cons 136 FCP.BFSSFixed52ColorPartitionFull.G132.block136_checked (checked_cons 137 FCP.BFSSFixed52ColorPartitionFull.G132.block137_checked (checked_cons 138 FCP.BFSSFixed52ColorPartitionFull.G134.block138_checked (checked_cons 139 FCP.BFSSFixed52ColorPartitionFull.G134.block139_checked (checked_cons 140 FCP.BFSSFixed52ColorPartitionFull.G140.block140_checked (checked_cons 141 FCP.BFSSFixed52ColorPartitionFull.G140.block141_checked (checked_cons 142 FCP.BFSSFixed52ColorPartitionFull.G142.block142_checked (checked_cons 143 FCP.BFSSFixed52ColorPartitionFull.G142.block143_checked (checked_cons 144 FCP.BFSSFixed52ColorPartitionFull.G144.block144_checked (checked_cons 145 FCP.BFSSFixed52ColorPartitionFull.G144.block145_checked (checked_cons 146 FCP.BFSSFixed52ColorPartitionFull.G146.block146_checked (checked_cons 147 FCP.BFSSFixed52ColorPartitionFull.G146.block147_checked (checked_cons 148 FCP.BFSSFixed52ColorPartitionFull.G148.block148_checked (checked_cons 149 FCP.BFSSFixed52ColorPartitionFull.G148.block149_checked (checked_cons 150 FCP.BFSSFixed52ColorPartitionFull.G150.block150_checked (checked_cons 151 FCP.BFSSFixed52ColorPartitionFull.G150.block151_checked (checked_cons 152 FCP.BFSSFixed52ColorPartitionFull.G148.block152_checked (checked_cons 153 FCP.BFSSFixed52ColorPartitionFull.G148.block153_checked (checked_cons 154 FCP.BFSSFixed52ColorPartitionFull.G150.block154_checked (checked_cons 155 FCP.BFSSFixed52ColorPartitionFull.G150.block155_checked (checked_cons 156 FCP.BFSSFixed52ColorPartitionFull.G156.block156_checked (checked_cons 157 FCP.BFSSFixed52ColorPartitionFull.G156.block157_checked (checked_cons 158 FCP.BFSSFixed52ColorPartitionFull.G158.block158_checked (checked_cons 159 FCP.BFSSFixed52ColorPartitionFull.G158.block159_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked5 : ∀ b ∈ ([160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 160 FCP.BFSSFixed52ColorPartitionFull.G160.block160_checked (checked_cons 161 FCP.BFSSFixed52ColorPartitionFull.G160.block161_checked (checked_cons 162 FCP.BFSSFixed52ColorPartitionFull.G162.block162_checked (checked_cons 163 FCP.BFSSFixed52ColorPartitionFull.G162.block163_checked (checked_cons 164 FCP.BFSSFixed52ColorPartitionFull.G164.block164_checked (checked_cons 165 FCP.BFSSFixed52ColorPartitionFull.G164.block165_checked (checked_cons 166 FCP.BFSSFixed52ColorPartitionFull.G166.block166_checked (checked_cons 167 FCP.BFSSFixed52ColorPartitionFull.G166.block167_checked (checked_cons 168 FCP.BFSSFixed52ColorPartitionFull.G164.block168_checked (checked_cons 169 FCP.BFSSFixed52ColorPartitionFull.G164.block169_checked (checked_cons 170 FCP.BFSSFixed52ColorPartitionFull.G166.block170_checked (checked_cons 171 FCP.BFSSFixed52ColorPartitionFull.G166.block171_checked (checked_cons 172 FCP.BFSSFixed52ColorPartitionFull.G172.block172_checked (checked_cons 173 FCP.BFSSFixed52ColorPartitionFull.G172.block173_checked (checked_cons 174 FCP.BFSSFixed52ColorPartitionFull.G174.block174_checked (checked_cons 175 FCP.BFSSFixed52ColorPartitionFull.G174.block175_checked (checked_cons 176 FCP.BFSSFixed52ColorPartitionFull.G176.block176_checked (checked_cons 177 FCP.BFSSFixed52ColorPartitionFull.G176.block177_checked (checked_cons 178 FCP.BFSSFixed52ColorPartitionFull.G178.block178_checked (checked_cons 179 FCP.BFSSFixed52ColorPartitionFull.G178.block179_checked (checked_cons 180 FCP.BFSSFixed52ColorPartitionFull.G180.block180_checked (checked_cons 181 FCP.BFSSFixed52ColorPartitionFull.G180.block181_checked (checked_cons 182 FCP.BFSSFixed52ColorPartitionFull.G182.block182_checked (checked_cons 183 FCP.BFSSFixed52ColorPartitionFull.G182.block183_checked (checked_cons 184 FCP.BFSSFixed52ColorPartitionFull.G180.block184_checked (checked_cons 185 FCP.BFSSFixed52ColorPartitionFull.G180.block185_checked (checked_cons 186 FCP.BFSSFixed52ColorPartitionFull.G182.block186_checked (checked_cons 187 FCP.BFSSFixed52ColorPartitionFull.G182.block187_checked (checked_cons 188 FCP.BFSSFixed52ColorPartitionFull.G188.block188_checked (checked_cons 189 FCP.BFSSFixed52ColorPartitionFull.G188.block189_checked (checked_cons 190 FCP.BFSSFixed52ColorPartitionFull.G190.block190_checked (checked_cons 191 FCP.BFSSFixed52ColorPartitionFull.G190.block191_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked6 : ∀ b ∈ ([192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 192 FCP.BFSSFixed52ColorPartitionFull.G160.block192_checked (checked_cons 193 FCP.BFSSFixed52ColorPartitionFull.G160.block193_checked (checked_cons 194 FCP.BFSSFixed52ColorPartitionFull.G162.block194_checked (checked_cons 195 FCP.BFSSFixed52ColorPartitionFull.G162.block195_checked (checked_cons 196 FCP.BFSSFixed52ColorPartitionFull.G164.block196_checked (checked_cons 197 FCP.BFSSFixed52ColorPartitionFull.G164.block197_checked (checked_cons 198 FCP.BFSSFixed52ColorPartitionFull.G166.block198_checked (checked_cons 199 FCP.BFSSFixed52ColorPartitionFull.G166.block199_checked (checked_cons 200 FCP.BFSSFixed52ColorPartitionFull.G164.block200_checked (checked_cons 201 FCP.BFSSFixed52ColorPartitionFull.G164.block201_checked (checked_cons 202 FCP.BFSSFixed52ColorPartitionFull.G166.block202_checked (checked_cons 203 FCP.BFSSFixed52ColorPartitionFull.G166.block203_checked (checked_cons 204 FCP.BFSSFixed52ColorPartitionFull.G172.block204_checked (checked_cons 205 FCP.BFSSFixed52ColorPartitionFull.G172.block205_checked (checked_cons 206 FCP.BFSSFixed52ColorPartitionFull.G174.block206_checked (checked_cons 207 FCP.BFSSFixed52ColorPartitionFull.G174.block207_checked (checked_cons 208 FCP.BFSSFixed52ColorPartitionFull.G176.block208_checked (checked_cons 209 FCP.BFSSFixed52ColorPartitionFull.G176.block209_checked (checked_cons 210 FCP.BFSSFixed52ColorPartitionFull.G178.block210_checked (checked_cons 211 FCP.BFSSFixed52ColorPartitionFull.G178.block211_checked (checked_cons 212 FCP.BFSSFixed52ColorPartitionFull.G180.block212_checked (checked_cons 213 FCP.BFSSFixed52ColorPartitionFull.G180.block213_checked (checked_cons 214 FCP.BFSSFixed52ColorPartitionFull.G182.block214_checked (checked_cons 215 FCP.BFSSFixed52ColorPartitionFull.G182.block215_checked (checked_cons 216 FCP.BFSSFixed52ColorPartitionFull.G180.block216_checked (checked_cons 217 FCP.BFSSFixed52ColorPartitionFull.G180.block217_checked (checked_cons 218 FCP.BFSSFixed52ColorPartitionFull.G182.block218_checked (checked_cons 219 FCP.BFSSFixed52ColorPartitionFull.G182.block219_checked (checked_cons 220 FCP.BFSSFixed52ColorPartitionFull.G188.block220_checked (checked_cons 221 FCP.BFSSFixed52ColorPartitionFull.G188.block221_checked (checked_cons 222 FCP.BFSSFixed52ColorPartitionFull.G190.block222_checked (checked_cons 223 FCP.BFSSFixed52ColorPartitionFull.G190.block223_checked (checked_nil))))))))))))))))))))))))))))))))

private theorem checked7 : ∀ b ∈ ([224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List (Fin 256)), blockCheck b.val = true :=
  checked_cons 224 FCP.BFSSFixed52ColorPartitionFull.G224.block224_checked (checked_cons 225 FCP.BFSSFixed52ColorPartitionFull.G224.block225_checked (checked_cons 226 FCP.BFSSFixed52ColorPartitionFull.G226.block226_checked (checked_cons 227 FCP.BFSSFixed52ColorPartitionFull.G226.block227_checked (checked_cons 228 FCP.BFSSFixed52ColorPartitionFull.G228.block228_checked (checked_cons 229 FCP.BFSSFixed52ColorPartitionFull.G228.block229_checked (checked_cons 230 FCP.BFSSFixed52ColorPartitionFull.G230.block230_checked (checked_cons 231 FCP.BFSSFixed52ColorPartitionFull.G230.block231_checked (checked_cons 232 FCP.BFSSFixed52ColorPartitionFull.G228.block232_checked (checked_cons 233 FCP.BFSSFixed52ColorPartitionFull.G228.block233_checked (checked_cons 234 FCP.BFSSFixed52ColorPartitionFull.G230.block234_checked (checked_cons 235 FCP.BFSSFixed52ColorPartitionFull.G230.block235_checked (checked_cons 236 FCP.BFSSFixed52ColorPartitionFull.G236.block236_checked (checked_cons 237 FCP.BFSSFixed52ColorPartitionFull.G236.block237_checked (checked_cons 238 FCP.BFSSFixed52ColorPartitionFull.G238.block238_checked (checked_cons 239 FCP.BFSSFixed52ColorPartitionFull.G238.block239_checked (checked_cons 240 FCP.BFSSFixed52ColorPartitionFull.G240.block240_checked (checked_cons 241 FCP.BFSSFixed52ColorPartitionFull.G240.block241_checked (checked_cons 242 FCP.BFSSFixed52ColorPartitionFull.G242.block242_checked (checked_cons 243 FCP.BFSSFixed52ColorPartitionFull.G242.block243_checked (checked_cons 244 FCP.BFSSFixed52ColorPartitionFull.G244.block244_checked (checked_cons 245 FCP.BFSSFixed52ColorPartitionFull.G244.block245_checked (checked_cons 246 FCP.BFSSFixed52ColorPartitionFull.G246.block246_checked (checked_cons 247 FCP.BFSSFixed52ColorPartitionFull.G246.block247_checked (checked_cons 248 FCP.BFSSFixed52ColorPartitionFull.G244.block248_checked (checked_cons 249 FCP.BFSSFixed52ColorPartitionFull.G244.block249_checked (checked_cons 250 FCP.BFSSFixed52ColorPartitionFull.G246.block250_checked (checked_cons 251 FCP.BFSSFixed52ColorPartitionFull.G246.block251_checked (checked_cons 252 FCP.BFSSFixed52ColorPartitionFull.G252.block252_checked (checked_cons 253 FCP.BFSSFixed52ColorPartitionFull.G252.block253_checked (checked_cons 254 FCP.BFSSFixed52ColorPartitionFull.G254.block254_checked (checked_cons 255 FCP.BFSSFixed52ColorPartitionFull.G254.block255_checked (checked_nil))))))))))))))))))))))))))))))))

theorem all_blocks_checked (b : Fin 256) : blockCheck b.val = true := by
  have he : List.finRange 256 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List (Fin 256)) := by decide +kernel
  have hm := List.mem_finRange b
  rw [he] at hm
  exact (checked_append checked0 (checked_append checked1 (checked_append checked2 (checked_append checked3 (checked_append checked4 (checked_append checked5 (checked_append checked6 (checked7)))))))) b hm

#print axioms all_blocks_checked

theorem all_blocks_covered : (allGroups.flatMap Plane01SourceGroup.blocks).Perm (List.finRange 256) := by
  change ([0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 64, 65, 34, 35, 66, 67, 36, 37, 40, 41, 68, 69, 72, 73, 38, 39, 42, 43, 70, 71, 74, 75, 44, 45, 76, 77, 46, 47, 78, 79, 48, 49, 80, 81, 50, 51, 82, 83, 52, 53, 56, 57, 84, 85, 88, 89, 54, 55, 58, 59, 86, 87, 90, 91, 60, 61, 92, 93, 62, 63, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 102, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 118, 119, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 137, 134, 135, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 152, 153, 150, 151, 154, 155, 156, 157, 158, 159, 160, 161, 192, 193, 162, 163, 194, 195, 164, 165, 168, 169, 196, 197, 200, 201, 166, 167, 170, 171, 198, 199, 202, 203, 172, 173, 204, 205, 174, 175, 206, 207, 176, 177, 208, 209, 178, 179, 210, 211, 180, 181, 184, 185, 212, 213, 216, 217, 182, 183, 186, 187, 214, 215, 218, 219, 188, 189, 220, 221, 190, 191, 222, 223, 224, 225, 226, 227, 228, 229, 232, 233, 230, 231, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 248, 249, 246, 247, 250, 251, 252, 253, 254, 255] : List (Fin 256)).Perm (List.finRange 256)
  decide +kernel

#print axioms all_blocks_covered

theorem literal_plane01_zero (m : Occupation) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3)
      (integerPacked (fun t => seedCoefficient t.val)) m = 0 :=
  packedPlane01_zero_of_groups allGroups all_blocks_checked all_blocks_covered m

#print axioms literal_plane01_zero

end FCP.BFSSFixed52ColorPartitionFull.GlobalAssembly
